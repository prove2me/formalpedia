-- Prove2me | solution 1 for Formalism.L2.Pj.curveUnit_unit_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:34:58.908963+00:00
-- url     : https://prove2.me/submissions/1ad1b323-9384-4df2-a175-61c1e1896ce1

import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_cf.hex_69.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocalUnitReduction_IsUnitMkOfForallPrime
import Definitions.hex_f3.hex_dc.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveUnit
import Theorems.hex_ef.hex_50.Thm_Formalism_L2_Pj_LocalUnitReduction_mem_of_forall_sup_ker
import Theorems.hex_0b.hex_3f.Thm_Formalism_L2_Pj_LocalUnitReduction_mem_sup_ker
import Theorems.hex_6a.hex_37.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_toOsK_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
  (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ) {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
variable {ι : Type} (Ω : ι → Type) [∀ Z, Field (Ω Z)] [∀ Z, Algebra B.KO (Ω Z)]
  (gF : ∀ Z, X.Forms →ₐ[B.KO] Ω Z)
namespace Formalism.L2.Pj
theorem _root_.solution [Fintype ι]
    (hInj : ∀ f : ↥(Frac0 X la w), (∀ Z, phiZ X la N (Ω Z) (gF Z) w f = 0) → f = 0)
    (hone : ∀ Q : Ideal ↥(Frac0 X la w), Q.IsPrime → Jid X la w ≤ Q → ∀ Z Z',
      RingHom.ker (phiZ X la N (Ω Z) (gF Z) w) ≤ Q → RingHom.ker (phiZ X la N (Ω Z') (gF Z') w) ≤ Q → Z = Z')
    (hloc : ∀ Z (r : RZs X la N (Ω Z) (gF Z) w), ∃ a p : ↥(Frac0 X la w),
      (∀ Q : Ideal ↥(Frac0 X la w), Q.IsPrime → Jid X la w ≤ Q →
        RingHom.ker (phiZ X la N (Ω Z) (gF Z) w) ≤ Q → p ∉ Q) ∧
      phiZ X la N (Ω Z) (gF Z) w p * r = phiZ X la N (Ω Z) (gF Z) w a)
    (hfd : FiniteDimensional (Kp X la N) (OsK X la w))
    (u : ↥(Frac0 X la w)) (hu : ∀ Z, IsUnit (phiZ X la N (Ω Z) (gF Z) w u)) :
    IsUnit (toOsK X la w u) := by
  classical
  have hmem : ∀ b : ↥(Frac0 X la w), b * u ∈ Jid X la w → b ∈ Jid X la w := by
    intro b hb
    refine LocalUnitReduction.mem_of_forall_sup_ker (Jid X la w) (R := fun Z => RZs X la N (Ω Z) (gF Z) w)
      (fun Z => phiZ X la N (Ω Z) (gF Z) w) hInj hone fun Z => ?_
    refine LocalUnitReduction.mem_sup_ker (Jid X la w) (R := fun Z => RZs X la N (Ω Z) (gF Z) w)
      (fun Z => phiZ X la N (Ω Z) (gF Z) w) (hloc Z) ?_
    obtain ⟨v, hv⟩ := hu Z
    have h1 : phiZ X la N (Ω Z) (gF Z) w (b * u) ∈
        Ideal.map (phiZ X la N (Ω Z) (gF Z) w) (Jid X la w) := Ideal.mem_map_of_mem _ hb
    rw [map_mul, ← hv] at h1
    have h2 := Ideal.mul_mem_right (↑v⁻¹ : RZs X la N (Ω Z) (gF Z) w) _ h1
    rwa [mul_assoc, Units.mul_inv, mul_one] at h2
  have hinj : Function.Injective (LinearMap.mulRight (Kp X la N) (toOsK X la w u)) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨b, rfl⟩ := toOsK_surjective X la w y
    rw [LinearMap.mulRight_apply, ← map_mul, toOsK_eq_zero_iff] at hy
    rw [toOsK_eq_zero_iff]
    exact hmem b hy
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
  rw [LinearMap.mulRight_apply] at hy
  exact IsUnit.of_mul_eq_one y (by rw [mul_comm]; exact hy)
end Formalism.L2.Pj
