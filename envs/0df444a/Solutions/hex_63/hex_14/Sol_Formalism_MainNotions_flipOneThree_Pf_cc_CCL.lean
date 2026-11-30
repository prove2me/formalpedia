-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cc_CCL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:18:30.00143+00:00
-- url     : https://prove2.me/submissions/24c838f7-680d-4a05-8131-987ce32ccc39

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
import Theorems.hex_1f.hex_22.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_one
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_bil
import Theorems.hex_2a.hex_41.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_latE
import Theorems.hex_dd.hex_cc.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_Re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
variable {p n' : ℕ} (R : RS p n') {m : ℕ}
variable {X₁ X₂ X : Fin n' → Fin (m + 1) → ℤ}
variable {R}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hIncl : DualHeightInclusion) {μ : Vsp R.Kf X₁ →ₗ[R.Kf] Vsp R.Kf X₂ →ₗ[R.Kf] Vsp R.Kf X} (hμ : IntB R μ)
    (hA : Ar 1 X = Ar 1 X₁ + Ar 1 X₂) (hdom : IsDominant X₂) (e : Edge R.W R.Qq (m + 1)) (he : IsEdge p n' 1 e)
    (x : Vsp R.Kf X₂) (hx1 : x ∈ HL (O := R.O) R.ι R.σ X₂ e.src) (hx2 : x ∈ Re p R.ι R.σ R.w 1 X₂ e) (t c : ℕ) :
    ∀ F ∈ CCL R X₁ t c e, μ F x ∈ CCL R X t c e := by
  intro F hF
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h := cc_bil μ (hμ _ (cc_latE R e he).1) h1 (cc_one hx1)
    rw [mul_one] at h
    exact h
  · exact cc_Re hμ hA e he F h2 x hx2
  · refine SetLike.mem_coe.2 ((Submodule.mem_iInf _).2 fun e' => (Submodule.mem_iInf _).2 fun hc => ?_)
    have h4 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (SetLike.mem_coe.1 h3) e') hc
    have hx3 : x ∈ Re p R.ι R.σ R.w 1 X₂ e' := by
      refine (hIncl p n' R.W R.Qq R.O R.Kf R.ι R.σ R.jO R.w R.std.1 m 1 X₂ hdom e' hc.1).1 ?_
      rw [hc.2.1]
      exact hx1
    have h := cc_bil μ (cc_Re hμ hA e' hc.1) h4 (cc_one hx3)
    rw [mul_one] at h
    exact h
end Formalism.MainNotions.flipOneThree.Pf
