-- Prove2me | solution 1 for UpperTheory.V.Lit.Bor.piHarm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T01:00:37.655748+00:00
-- url     : https://prove2.me/submissions/2283d209-9bc6-4c17-93b0-0133349b6222

import Definitions.hex_8a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_DerivativeRightTranslateL2
import Definitions.hex_57.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_CasTens
import Definitions.hex_5d.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_CasZero
import Definitions.hex_87.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_AbsHarm
import Definitions.hex_e6.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_PiForm
import Definitions.hex_8b.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_OneEig
import Definitions.hex_c3.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_EllFacts
import Definitions.hex_dc.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_QdetIntertw
import Definitions.hex_f2.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_ActOpApply
import Definitions.hex_a4.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_TensDer
import Definitions.hex_dc.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_InfAbs
import Definitions.hex_6d.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_PiHarm
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_left
import Theorems.hex_2f.hex_78.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_right
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3
import Theorems.hex_91.hex_f2.Thm_UpperTheory_V_AlgRepEndIrreducible_infAbs
import Theorems.hex_41.hex_b1.Thm_UpperTheory_V_AlgRepEndIrreducible_lieA_commute
import Theorems.hex_5f.hex_e5.Thm_UpperTheory_V_AlgRepEndIrreducible_tensA
import Theorems.hex_e4.hex_75.Thm_UpperTheory_V_AlgRepEndIrreducible_tensB
import Theorems.hex_5c.hex_13.Thm_UpperTheory_V_AlgRepEndIrreducible_tensDer
import Theorems.hex_ac.hex_9a.Thm_UpperTheory_V_Lit_Bor_absHarm
import Theorems.hex_20.hex_5c.Thm_UpperTheory_V_Lit_Bor_casTens
import Theorems.hex_7d.hex_90.Thm_UpperTheory_V_Lit_Bor_casZero
import Theorems.hex_9b.hex_99.Thm_UpperTheory_V_Lit_Bor_ellFacts
import Theorems.hex_e2.hex_32.Thm_UpperTheory_V_Lit_Bor_oneEig
import Theorems.hex_6c.hex_37.Thm_UpperTheory_V_Lit_Bor_piForm
import Theorems.hex_8b.hex_4f.Thm_UpperTheory_V_Lit_Bor_shift_add_shift
import Theorems.hex_65.hex_19.Thm_UpperTheory_V_Lit_Bor_shift_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible UpperTheory.V.Lit UpperTheory.V.Lit.Bor
open scoped TensorProduct
private theorem piHarm_abs (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a n : ℕ) (e : Fin n → Herm E a)
    (he : IsFrame e) (M : Type) [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]
    (κ : Kinf E a → Module.End ℂ M) (A B : Lie E a →ₗ[ℝ] Module.End ℂ M) (r : ℝ)
    (a1 : IsLieHom A) (b1 : IsLieHom B) (hab : ∀ X Y, Commute (A X) (B Y))
    (a2 : ∀ (k : Kinf E a) (X : Matrix (Fin a) (Fin a) (Cinf E)), κ k * A (toL X) = A (toL (k.1 * X * star k.1)) * κ k)
    (b2 : ∀ (k : Kinf E a) (X : Matrix (Fin a) (Fin a) (Cinf E)), κ k * B (toL X) = B (toL (k.1 * X * star k.1)) * κ k)
    (hder : SepDer κ (A + B)) (c : ℂ) (hc : ∀ m, (cas (shift B (-r)) e - cas (shift A r) e) m = c • m)
    (hC : HasCohomology κ (A + B)) (H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (hH : IsPos H ⊤)
    (hadj : ∀ (X : Herm E a) x y, H x ((A + B) (toL X.1) y) = H (adj A B r (toL X.1) x) y)
    (q : ℕ) (ω : Herm E a [⋀^Fin q]→ₗ[ℝ] M) (hω : IsCochain κ ω) :
    dCo (A + B) ω = 0 ∧ Coclosed (adj A B r) e ω := by
  obtain ⟨-, -, l3, l4⟩ := ellFacts E a
  have hA := l4 _ A r a1
  have hB := l4 _ B (-r) b1
  have hsum := shift_add_shift A B r
  have hcom : ∀ X Y, Commute (shift A r X) (shift B (-r) Y) := fun X Y => by
    rw [shift_apply, shift_apply]
    exact ((hab X Y).add_right ((Commute.one_right _).smul_right _)).add_left ((Commute.one_left _).smul_left _)
  have hinf : ∀ (q : ℕ) (ω : Herm E a [⋀^Fin q]→ₗ[ℝ] M), IsCochain κ ω → InfEq (shift A r + shift B (-r)) ω := by
    rw [hsum]
    exact infAbs E a M κ (A + B) hder
  have hK : ∀ (k : Kinf E a) (X : Herm E a), κ k * (shift B (-r) - shift A r) (toL X.1) =
      (shift B (-r) - shift A r) (toL (adHerm k X).1) * κ k := fun k X => by
    have e1 : (adHerm k X).1 = k.1 * X.1 * star k.1 := rfl
    rw [e1, LinearMap.sub_apply, LinearMap.sub_apply, shift_apply, shift_apply, shift_apply, shift_apply, l3 k X.1,
      mul_sub, sub_mul, mul_add, mul_add, add_mul, add_mul, a2, b2, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, mul_one, one_mul]
  have hc0 : c = 0 := casZero E a n e he M κ _ _ hA hB hcom hK hinf c hc (by rw [hsum]; exact hC)
  have hcas : cas (shift B (-r)) e = cas (shift A r) e :=
    sub_eq_zero.1 (LinearMap.ext fun m => by rw [hc m, hc0, zero_smul]; rfl)
  have := absHarm E a n e he M _ _ hA hB hcom hcas H hH (by rw [hsum]; exact hadj) q ω (hinf q ω hω)
  rw [hsum] at this
  exact this
end

set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible UpperTheory.V.Lit UpperTheory.V.Lit.Bor
open scoped TensorProduct
namespace UpperTheory.V.Lit.Bor
theorem _root_.solution :
    UpperTheory.V.Lit.Bor.PiHarm := by
  intro E _ _ _ a ha n e he π Ξ r hr hC q ω hω
  obtain ⟨a1, a2, -⟩ := tensA E a π Ξ
  obtain ⟨b1, b2, -⟩ := tensB E a π Ξ
  obtain ⟨c, hc⟩ := casTens E a n e he π Ξ r
  obtain ⟨H, hH, hadj⟩ := piForm E a ha π Ξ r (oneEig E a π Ξ r hr hC)
  exact piHarm_abs E a n e he _ (tensorK π Ξ) (lieA π Ξ) (lieB π Ξ) r a1 b1 (lieA_commute π Ξ) a2 b2
    (tensDer E a π Ξ) c hc hC H hH hadj q ω hω
end UpperTheory.V.Lit.Bor
