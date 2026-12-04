-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.isWDOf_wdOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:00:06.680798+00:00
-- url     : https://prove2.me/submissions/3aa8cc8f-711d-4155-b24d-a32c2c9d80f1

import Mathlib
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Theorems.hex_ba.hex_cb.Thm_GlobalTheory_WeilDeligne_exists_isMonodromy
import Theorems.hex_11.hex_39.Thm_GlobalTheory_WeilDeligne_exists_isWDOf_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
open MonodromyThm
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {r : G E Ω →* GL n (Qbar l)}
variable (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ι : Qbar l ≃+* ℂ)
  (hr : Continuous fun g => (r g : Matrix n n (Qbar l)))
include hl hr
namespace GlobalTheory.WeilDeligne
theorem _root_.solution : IsWDOf ι r (wdOf h hl ι r) := by
  obtain ⟨x, hx⟩ := (exists_isWDOf_iff (h := h) (ι := ι) hl (isTameChar_tameL h hl)).mpr
    (exists_isMonodromy h hl (isTameChar_tameL h hl) hr)
  rwa [hx.wdOf_eq hl]
end GlobalTheory.WeilDeligne
