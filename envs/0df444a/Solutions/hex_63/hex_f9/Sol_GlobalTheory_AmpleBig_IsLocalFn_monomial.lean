-- Prove2me | solution 1 for GlobalTheory.AmpleBig.IsLocalFn.monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:17:48.006481+00:00
-- url     : https://prove2.me/submissions/6beb79c5-9780-41c3-bfb2-030257b463af

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_cd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLeGlobalSectionsDimLineBundlePow
import Theorems.hex_43.hex_71.Thm_GlobalTheory_AmpleBig_IsLocalFn_mul
import Theorems.hex_2b.hex_fc.Thm_GlobalTheory_AmpleBig_IsLocalFn_pow
import Theorems.hex_f7.hex_7f.Thm_GlobalTheory_AmpleBig_IsLocalFn_prod
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
open GlobalTheory
open GlobalTheory.AmpleBig
variable {X : Scheme.{0}} {L : LB X}
open GlobalTheory.AmpleBig.IsLocalFn
variable {J : PUnit → L.ι} {V : X.Opens} {h : V ≤ powChart L J} {m n : ℕ} {r r' : Γ(X, V)}
namespace GlobalTheory.AmpleBig.IsLocalFn
theorem _root_.solution {e : ℕ} {σ : Γ(X, V)} {y : Fin e → Γ(X, V)} (hσ : IsLocalFn h m σ)
    (hy : ∀ i, IsLocalFn h m (σ * y i)) (α : Fin e → Fin (n + 1)) :
    IsLocalFn h (m * (e + 1) * n) (σ ^ (n * (e + 1)) * ∏ i, y i ^ (α i : ℕ)) := by
  have h₁ : ∀ i, IsLocalFn h (m * n) (σ ^ n * y i ^ (α i : ℕ)) := fun i => by
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (α i).2)
    have := ((hy i).pow (α i)).mul (hσ.pow c)
    rw [← mul_add, ← hc] at this
    convert this using 1
    generalize (α i : ℕ) = a at hc ⊢
    rw [hc]
    ring
  have h₂ := (prod Finset.univ h₁).mul (hσ.pow n)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h₂
  convert h₂ using 1 <;> ring
end GlobalTheory.AmpleBig.IsLocalFn
