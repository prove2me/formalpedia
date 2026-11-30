-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_col_zero_a132c70a4a95
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:40:34.974134+00:00
-- url     : https://prove2.me/submissions/5e31600f-547b-4d01-88b1-66131511169c

import Mathlib
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAltSucc
import Definitions.hex_db.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisFurther
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Definitions.hex_03.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_UpdateEraseSubset
import Theorems.hex_20.hex_14.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_d_eval_29d77949287b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ} {x : Fin (N + 1) → Ω} {y : (Σ k, ι k) → Ω}
  {M : Kleiman.Chart x → (∀ k, Finset (ι k)) → Submodule F Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace DoubleCech
theorem _root_.solution (hMJ : ∀ (J J' : Kleiman.Chart x) I, J.1 ⊆ J'.1 → M J I ≤ M J' I)
    (hM : ∀ J I, ¬ CellMeets y I → M J I = ⊥)
    {B : (∀ k, Finset (ι k)) → Submodule F Ω} (hB : ∀ I, ¬ CellMeets y I → B I = ⊥)
    (hcol : ∀ I : ∀ k, Finset (ι k), (∀ k, (I k).Nonempty) → CellMeets y I → CechAugExact F (fun J => M J I) (B I))
    (q : ℕ) :
    LinearMap.ker (DoubleCech.vD M hMJ q 0) =
      LinearMap.range (DoubleCech.colAug y B M hB (fun I hI hm => (hcol I hI hm).1) q) := by
  classical
  refine le_antisymm (fun s hs => ?_) ?_
  · have hex : ∀ c : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι q, ∃ b ∈ B c.1, ∀ J, s.1 J c = b := by
      intro c
      by_cases h : CellMeets y c.1
      · refine (hcol c.1 c.2.1 h).2.1 (fun J => s.1 J c) ?_ ?_
        · rw [Kleiman.Cech.Cdeg, Submodule.mem_pi]
          exact fun J _ => DoubleCech.mem_dsub.1 s.2 J c
        · rw [DoubleCech.d_eval]
          funext J
          exact congrFun (congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 hs)) J) c
      · refine ⟨0, Submodule.zero_mem _, fun J => ?_⟩
        have h0 := DoubleCech.mem_dsub.1 s.2 J c
        rw [hM J.1 c.1 h, Submodule.mem_bot] at h0
        exact h0
    choose b hb hbs using hex
    exact ⟨⟨b, mem_cellCOf.2 hb⟩, Subtype.ext (funext fun J => funext fun c => (hbs c J).symm)⟩
  · rintro _ ⟨b, rfl⟩
    rw [LinearMap.mem_ker]
    exact Subtype.ext (Kleiman.Cech.d_zero_of_compat
      (ρ := fun _ _ _ => (LinearMap.id : (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι q → Ω) →ₗ[F] _))
      (fun _ => (b : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι q → Ω)) (fun _ _ _ => rfl))
end DoubleCech
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
