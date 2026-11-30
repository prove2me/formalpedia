-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_dp_of_std_79380e42548e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:19:36.24473+00:00
-- url     : https://prove2.me/submissions/02849ff1-fcd0-4d01-93f2-5ee4a233fe7f

import Mathlib
import Definitions.hex_2f.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsDividedPowersAug
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_6e.hex_12.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_RingTrunc
import Theorems.hex_2b.hex_5f.Thm_GlobalTheory_PDA_PDPoly_e_one_mem_ext
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R B : Type} [CommRing R] [CommRing B] {I : Ideal R} {J : Ideal B}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (δ : DividedPowers J) (Q : PDPoly B) (η : DividedPowers (Q.ext J)) (hQ : Q.IsStd δ η)
    {C : Type} [CommRing C] {L : Ideal C} (θ : DividedPowers L) (F : Q.P →+* C) (c : C) (hc : c ∈ L)
    (hF : IsDPMorphism δ θ (F.comp (algebraMap B Q.P))) (he : ∀ n, F (Q.e n) = θ.dpow n c) :
    IsDPMorphism η θ F := by
  have hS : Q.ext J = Ideal.span ((algebraMap B Q.P) '' (J : Set B) ∪ Set.range (fun m : ℕ => Q.e (m + 1))) := by
    rw [Ideal.span_union]
    rfl
  have h1 : Q.e 1 ∈ Q.ext J := Q.e_one_mem_ext J
  refine IsDPMorphism.on_span η θ hS ?_ ?_
  · rintro s (⟨b, hb, rfl⟩ | ⟨m, rfl⟩)
    · rw [← RingHom.comp_apply]
      exact hF.1 (Ideal.mem_map_of_mem _ hb)
    · rw [he]
      exact θ.dpow_mem (Nat.succ_ne_zero m) hc
  · rintro n s (⟨b, hb, rfl⟩ | ⟨m, rfl⟩)
    · rw [hQ.dp.dpow_comp b hb, ← RingHom.comp_apply, ← RingHom.comp_apply, hF.dpow_comp b hb]
    · show F (η.dpow n (Q.e (m + 1))) = θ.dpow n (F (Q.e (m + 1)))
      rw [he, ← hQ.var (m + 1), η.dpow_comp (Nat.succ_ne_zero m) h1, map_mul, map_natCast, hQ.var, he,
        θ.dpow_comp (Nat.succ_ne_zero m) hc]
end FubiniStudyChowHeightFormula₂.Adr
