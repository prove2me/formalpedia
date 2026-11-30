-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.fZK_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:27:52.547252+00:00
-- url     : https://prove2.me/submissions/018199c2-242c-447e-8a56-651faf324c33

import Definitions.hex_ad.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WTrans
import Definitions.hex_17.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsOfGOrbNe
import Definitions.hex_fa.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ScalarComm
import Theorems.hex_b5.hex_39.Thm_UpperTheory_V_Z_Sym_Loc_scalar_comm
import Theorems.hex_c7.hex_b7.Thm_UpperTheory_V_Z_Sym_Loc_fzkLaw
import Theorems.hex_b0.hex_41.Thm_UpperTheory_V_Z_Sym_Loc_mem_ZK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution (L : IsLoc O Δ) {χ : Kˣ →* ℂˣ} (hχ : Unr O χ) {u : GL (Fin 2) K} (hu : u ∈ ZK O K) (g : GL (Fin 2) K) :
    fZK O χ (u⁻¹ * g * u) = fZK O χ g := by
  obtain ⟨hout, hin⟩ := fzkLaw O K Δ L χ hχ
  obtain ⟨z, k, rfl⟩ := mem_ZK.mp hu
  by_cases hg : g ∈ ZK O K
  · obtain ⟨w, k', rfl⟩ := mem_ZK.mp hg
    have e1 : Matrix.GeneralLinearGroup.map (algebraMap O K) k' * Matrix.GeneralLinearGroup.scalar (Fin 2) z =
        Matrix.GeneralLinearGroup.scalar (Fin 2) z * Matrix.GeneralLinearGroup.map (algebraMap O K) k' :=
      (scalar_comm z _).symm
    have e2 : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) w *
        Matrix.GeneralLinearGroup.scalar (Fin 2) z = Matrix.GeneralLinearGroup.scalar (Fin 2) w := by
      rw [← map_inv, ← map_mul, ← map_mul, mul_comm z⁻¹ w, mul_assoc, inv_mul_cancel, mul_one]
    have e3 : (Matrix.GeneralLinearGroup.map (algebraMap O K) k)⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) w =
        Matrix.GeneralLinearGroup.scalar (Fin 2) w * (Matrix.GeneralLinearGroup.map (algebraMap O K) k)⁻¹ :=
      (scalar_comm w _).symm
    have key : (Matrix.GeneralLinearGroup.scalar (Fin 2) z * Matrix.GeneralLinearGroup.map (algebraMap O K) k)⁻¹ *
        (Matrix.GeneralLinearGroup.scalar (Fin 2) w * Matrix.GeneralLinearGroup.map (algebraMap O K) k') *
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z * Matrix.GeneralLinearGroup.map (algebraMap O K) k) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) w * Matrix.GeneralLinearGroup.map (algebraMap O K) (k⁻¹ * k' * k) := by
      rw [mul_inv_rev, map_mul, map_mul, map_inv]
      calc _ = (Matrix.GeneralLinearGroup.map (algebraMap O K) k)⁻¹ *
            ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) w *
            (Matrix.GeneralLinearGroup.map (algebraMap O K) k' * Matrix.GeneralLinearGroup.scalar (Fin 2) z)) *
            Matrix.GeneralLinearGroup.map (algebraMap O K) k := by
            simp only [mul_assoc]
        _ = (Matrix.GeneralLinearGroup.map (algebraMap O K) k)⁻¹ *
            ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) w *
            Matrix.GeneralLinearGroup.scalar (Fin 2) z) * Matrix.GeneralLinearGroup.map (algebraMap O K) k' *
            Matrix.GeneralLinearGroup.map (algebraMap O K) k := by
            rw [e1]
            simp only [mul_assoc]
        _ = _ := by
            rw [e2, e3]
            simp only [mul_assoc]
    rw [key, hin w _ ⟨_, rfl⟩, hin w _ ⟨_, rfl⟩]
  · have hg' : (Matrix.GeneralLinearGroup.scalar (Fin 2) z * Matrix.GeneralLinearGroup.map (algebraMap O K) k)⁻¹ * g *
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z * Matrix.GeneralLinearGroup.map (algebraMap O K) k) ∉ ZK O K := by
      intro h
      apply hg
      have := (ZK O K).mul_mem ((ZK O K).mul_mem hu h) ((ZK O K).inv_mem hu)
      simpa [mul_assoc] using this
    rw [hout _ hg', hout _ hg]
end UpperTheory.V.Z.Sym.Loc
