-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.fix_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:25:54.229145+00:00
-- url     : https://prove2.me/submissions/d0e2b331-0699-457a-b91d-a1e6662a02a7

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Theorems.hex_1a.hex_a3.Thm_UpperTheory_V_Z_Sym_Loc_PS_fix_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
variable [IsDomain O] [IsDiscreteValuationRing O]
namespace UpperTheory.V.Z.Sym.Loc.PS
theorem _root_.solution {Δ : K} (L : IsLoc O Δ) {S : Set (Etau K τ)} {t t' : K} {y : (Etau K τ)ˣ} (hy : Gen O τ S y)
    (h : IsFixP O τ t S) (h' : IsFixP O τ t' S) (ht : t ≠ 0) (ht' : t' ≠ 0) :
    ∃ ε : Oˣ, t' = algebraMap O K ε * t := by
  haveI := L.frac
  obtain ⟨r, hr⟩ := fix_div L hy h h' ht
  obtain ⟨r', hr'⟩ := fix_div L hy h' h ht'
  have e : algebraMap O K (r * r') = 1 := by
    rw [map_mul]
    apply mul_right_cancel₀ ht
    rw [hr] at hr'
    linear_combination -hr'
  have e2 : r * r' = 1 := IsFractionRing.injective O K (by rw [e, map_one])
  exact ⟨⟨r, r', e2, by rw [mul_comm]; exact e2⟩, hr⟩
end UpperTheory.V.Z.Sym.Loc.PS
