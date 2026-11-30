-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.clsD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:33:35.307128+00:00
-- url     : https://prove2.me/submissions/778bb896-ab23-472b-9ef5-bb8e8892c9cd

import Definitions.hex_b4.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSStab
import Definitions.hex_31.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSAbs
import Definitions.hex_c9.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSApx
import Definitions.hex_0a.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSClsD
import Theorems.hex_67.hex_ff.Thm_UpperTheory_V_Z_Sym_Glob_Dm_unit
import Theorems.hex_17.hex_69.Thm_UpperTheory_V_Z_Sym_Glob_apx_L
import Theorems.hex_17.hex_a4.Thm_UpperTheory_V_Z_Sym_Glob_cls_abs_unit
import Theorems.hex_5d.hex_46.Thm_UpperTheory_V_Z_Sym_Glob_coords_glob
import Theorems.hex_1d.hex_e0.Thm_UpperTheory_V_Z_Sym_Glob_den_DA
import Theorems.hex_05.hex_0f.Thm_UpperTheory_V_Z_Sym_Glob_exists_nat_mul
import Theorems.hex_f6.hex_fd.Thm_UpperTheory_V_Z_Sym_Glob_isIntegral_star
import Theorems.hex_b4.hex_58.Thm_UpperTheory_V_Z_Sym_Glob_mem_DX
import Theorems.hex_20.hex_d1.Thm_UpperTheory_V_Z_Sym_Glob_mem_KD
import Theorems.hex_4a.hex_b5.Thm_UpperTheory_V_Z_Sym_Glob_mt_mem
import Theorems.hex_d2.hex_d1.Thm_UpperTheory_V_Z_Sym_Glob_ne_zero_of_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F] {Δ : F}
private theorem psiA_apply (g : DA Δ) (v : Pl F) : (psiA Δ g : MA Δ) v = mt (g.1 v) := rfl
private theorem finite_lat (hΔ : Δ ≠ 0) : Module.Finite ℤ ((RA Δ).comap (jA Δ)) := by
  obtain ⟨m, hm0, hm⟩ := exists_nat_mul Δ
  have hc : (2 * m * Δ : F) ≠ 0 := by simp [hΔ, hm0]
  have hi := fun (y : (RA Δ).comap (jA Δ)) i => coords_glob (a := y.1.1 0 i) (fun v => (y.2 v).2 0 i) hm
  let ψ : (RA Δ).comap (jA Δ) →+ (Fin 2 → 𝓞 F × 𝓞 F) :=
    { toFun := fun y i => (⟨_, (hi y i).1⟩, ⟨_, (hi y i).2⟩)
      map_zero' := funext fun i => Prod.ext (Subtype.ext (mul_zero _)) (Subtype.ext (mul_zero _))
      map_add' := fun x y => funext fun i => Prod.ext (Subtype.ext (mul_add _ _ _)) (Subtype.ext (mul_add _ _ _)) }
  refine Module.Finite.of_injective ψ.toIntLinearMap fun x y h => Subtype.ext (Subtype.ext ?_)
  have e : ∀ i, x.1.1 0 i = y.1.1 0 i := fun i => QuadraticAlgebra.ext
    (mul_left_cancel₀ hc (congrArg (fun p : 𝓞 F × 𝓞 F => (p.1 : F)) (congrFun h i)))
    (mul_left_cancel₀ hc (congrArg (fun p : 𝓞 F × 𝓞 F => (p.2 : F)) (congrFun h i)))
  ext i j : 1
  fin_cases i <;> fin_cases j
  · exact e 0
  · exact e 1
  · exact x.1.2.2.trans (e 1 ▸ y.1.2.2.symm)
  · exact x.1.2.1.trans (e 0 ▸ y.1.2.1.symm)
private theorem dense_lat (hΔ : Δ ≠ 0) (r : MA Δ) (hr : r ∈ RA Δ) (n : ℕ) (hn : n ≠ 0) :
    ∃ x : Dm Δ, ∃ r' ∈ RA Δ, r = jA Δ x + n * r' := by
  choose x s h using fun i => apx_L hΔ (fun v => r v 0 i) (fun v => (hr v).2 0 i) n hn
  refine ⟨⟨!![x 0, x 1; -star (x 1), star (x 0)], rfl, rfl⟩, fun v => !![s 0 v, s 1 v; -star (s 1 v), star (s 0 v)],
    fun v => ⟨⟨rfl, rfl⟩, fun i j => ?_⟩, funext fun v => ?_⟩
  · fin_cases i <;> fin_cases j
    · exact (h 0 v).1
    · exact (h 1 v).1
    · exact (isIntegral_star (h 1 v).1).neg
    · exact isIntegral_star (h 0 v).1
  · have e : ∀ y : Lsq F Δ, lmap (cv v) Δ (star y) = star (lmap (cv v) Δ y) := fun y => by ext <;> simp [lmap]
    rw [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, ← nsmul_eq_mul]
    ext i j : 1
    fin_cases i <;> fin_cases j
    · simpa [jA] using (h 0 v).2
    · simpa [jA] using (h 1 v).2
    · refine (hr v).1.2.trans ?_
      rw [(h 1 v).2]
      simp [jA, e, add_comm]
    · refine (hr v).1.1.trans ?_
      rw [(h 0 v).2]
      simp [jA, e]
end UpperTheory.V.Z.Sym.Glob
end
end

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F] {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution [IsTotallyReal F] (hneg : ∀ σ : F →+* ℝ, σ Δ < 0) (ι : DX Δ →* DA Δ) (hι : IsIotaD ι) :
    ∃ Y : Finset (DA Δ), ∀ g, ∃ γ, ∃ y ∈ Y, ∃ k ∈ (rpg _ _).box (fun v : Pl F => KD (cv v Δ) (Ov v)), g = ι γ * y * k := by
  have hΔ := ne_zero_of_neg hneg
  have := finite_lat hΔ
  have : CharZero (Dm Δ) := ⟨fun a b h => by
    have h1 := congrArg (fun x : Dm Δ => (x.1 0 0).re) h
    simpa [Matrix.natCast_apply] using h1⟩
  have : NoZeroDivisors (Dm Δ) := ⟨fun {a b} h => or_iff_not_imp_left.2 fun ha =>
    Subtype.ext ((Dm_unit hneg a ha).mul_right_eq_zero.1 (congrArg Subtype.val h))⟩
  have : IsDomain (Dm Δ) := NoZeroDivisors.to_isDomain _
  refine cls_abs_unit (jA Δ) (RA Δ) (psiA Δ) ι _ (fun k h1 h2 => Subgroup.mem_iInf.2 fun v => mem_KD.2 ⟨(h1 v).2, (h2 v).2⟩)
    (fun x hx => ?_) (fun g => ?_) (dense_lat hΔ)
  · refine ⟨⟨(Dm_unit hneg x hx).unit, mem_DX.2 x.2⟩, funext fun v => ?_⟩
    rw [psiA_apply, hι]
    rfl
  · obtain ⟨n, hn, h⟩ := den_DA g
    refine ⟨n, hn, fun v => ⟨mul_mem (natCast_mem _ n) (mt_mem _), fun i j => ?_⟩⟩
    rw [Pi.mul_apply, Pi.natCast_apply, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]
    exact h v i j
end UpperTheory.V.Z.Sym.Glob
