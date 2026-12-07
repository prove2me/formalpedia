-- Prove2me | solution 1 for UpperTheory.V.Odd.zKill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:13:27.536564+00:00
-- url     : https://prove2.me/submissions/74b86713-1de1-4525-ab37-eaa9260b6cb7

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_86.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ResKill
import Definitions.hex_48.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_TotKill
import Definitions.hex_e8.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_NearLevel
import Definitions.hex_c4.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ContinuousToTorsionBounded
import Definitions.hex_b7.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZKill
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_ca.hex_0d.Thm_UpperTheory_V_Odd_Z1_H1_qz_twist_l_power_torsion
import Theorems.hex_f9.hex_fa.Thm_UpperTheory_V_Odd_congr
import Theorems.hex_26.hex_48.Thm_UpperTheory_V_Odd_resKill
import Theorems.hex_90.hex_43.Thm_UpperTheory_V_Odd_totKill
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd
namespace UpperTheory.V.Odd
theorem _root_.solution :
    ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (D : LData E Ω l) (e : ℕ) (N : ℕ) [NeZero N] (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E)), IsCycAct Ω N ρ → 1 ≤ e → Procyc E Ω l → l ∣ N → ∀ (a : ℕ) (ha : a.Coprime N), Odd a → ∃ z : MonoidAlgebra ℤ_[l] (Gq ρ), IsInt l z (yEl (e + 1) a ha (piQ ρ)⁻¹) ∧ ∀ x ∈ Sha D (e : ℤ), (actRep D (e : ℤ) ρ).asAlgebraHom z (N.totient • x) = 0 := by
  intro E Ω _ _ _ _ _ l _ D e N _ ρ hcyc he hpro hlN a ha hodd
  obtain ⟨z, hz, hcong⟩ := Odd.congr l (Gq ρ) N (piQ ρ)⁻¹ e a ha hodd hlN
  refine ⟨z, hz, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := (Z1_H1_qz_twist_l_power_torsion E Ω l D (e : ℤ)).2 x
  obtain ⟨m₁, hm₁⟩ := hcong r
  have hal : a.Coprime (N * l) := Nat.Coprime.mul_right ha (Nat.Coprime.coprime_dvd_right hlN ha)
  obtain ⟨m₂, hm₂⟩ := resKill E Ω l D e N ρ hcyc a hodd hal x hx
  set m := max m₁ m₂
  haveI : NeZero (N * l ^ m) := ⟨Nat.mul_ne_zero (NeZero.ne N) (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)⟩
  have hNM : N ∣ N * l ^ m := Dvd.intro _ rfl
  obtain ⟨w, hw⟩ := hm₁ m (le_max_left _ _) (N * l ^ m) hNM rfl
  have hres := hm₂ m (le_max_right _ _) (N * l ^ m) hNM rfl
  rw [hw] at hres
  have hzero : ((actRep D (e : ℤ) ρ).asAlgebraHom ((l : ℤ_[l]) ^ r • w)) x = 0 := by
    rw [map_smul, LinearMap.smul_apply, ← LinearMap.map_smul, hr, map_zero]
  have he0 : (e : ℤ) ≠ 0 := by omega
  have htot := totKill E Ω l D (e : ℤ) N he0 hpro (((actRep D (e : ℤ) ρ).asAlgebraHom z) x) (fun u hu => by
    have h1 := hres u hu
    rwa [map_add, LinearMap.add_apply, hzero, add_zero] at h1)
  rw [map_nsmul]
  exact htot
end UpperTheory.V.Odd
