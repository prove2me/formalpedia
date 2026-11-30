-- Prove2me | solution 1 for GlobalTheory.PeterssonCompare.quotInt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:26:16.024864+00:00
-- url     : https://prove2.me/submissions/2451f147-952d-47bc-8850-e8d923586b7f

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Theorems.hex_5e.hex_22.Thm_GlobalTheory_PeterssonCompare_iSup_inj_eq
import Theorems.hex_af.hex_10.Thm_GlobalTheory_PeterssonCompare_mat_frameOf
import Theorems.hex_e8.hex_bd.Thm_GlobalTheory_PeterssonCompare_frameOf_mem_dom
import Theorems.hex_48.hex_a9.Thm_GlobalTheory_PeterssonCompare_frameOf_injective
import Theorems.hex_89.hex_72.Thm_GlobalTheory_PeterssonCompare_lact_frameOf
import Theorems.hex_a7.hex_aa.Thm_GlobalTheory_PeterssonCompare_exists_translation
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeterssonCompare
open MeasureTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable (X : Data E r)
namespace GlobalTheory.PeterssonCompare
theorem _root_.solution {Λ : Subgroup (RealGrp X)} [Countable Λ]
    (hΛ : ∀ s, s ∈ Λ ↔ ∃ γ ∈ X.Γ, lact γ (baseFr X) = frameOf X s) {𝓕 : Set (RealGrp X)}
    (h𝓕 : IsFundamentalDomain Λ 𝓕 (haarR X)) {F : Frame X.Ψ r → ℝ≥0∞}
    (hF : ∀ γ ∈ X.Γ, ∀ x ∈ X.dom, F (lact γ x) = F x) :
    quotInt X F = ∫⁻ g in 𝓕, F (frameOf X g) ∂(haarR X) := by
  rw [← iSup_inj_eq h𝓕 (Φ := fun g => F (frameOf X g))]
  · unfold quotInt
    refine iSup_congr fun D => iSup_congr fun _ => iSup_congr_Prop ⟨fun h s g hg hs => ?_, fun h γ hγ g hg g' hg' e => ?_⟩
      fun _ => rfl
    · obtain ⟨γ, hγ, e⟩ := (hΛ s).1 s.2
      have h1 := h γ hγ g hg _ hs (lact_frameOf X e g)
      have h2 : frameOf X s = frameOf X 1 := by
        rw [← e, h1]
        funext τ
        show ((1 : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 * mat (baseFr X) τ = mat (frameOf X 1) τ
        rw [mat_frameOf]
        simp
      exact Subtype.ext (frameOf_injective X h2)
    · obtain ⟨s, hs⟩ := exists_translation X hγ
      have h1 : s * g = g' := frameOf_injective X ((lact_frameOf X hs g).symm.trans e)
      have h2 : s = 1 := congrArg Subtype.val (h ⟨s, (hΛ s).2 ⟨γ, hγ, hs⟩⟩ g hg (by
        show s * g ∈ D
        rw [h1]; exact hg'))
      refine X.Γ_free γ hγ _ (frameOf_mem_dom X g) (fun _ => (1 : Matrix (Fin r) (Fin r) ℂ))
        (fun τ => ⟨?_, fun a b hab => Matrix.one_apply_ne hab.ne'⟩) ?_
      · show (1 : Matrix (Fin r) (Fin r) ℂ).det ≠ 0
        simp
      · rw [lact_frameOf X hs, h2, one_mul]
        funext τ
        exact (Matrix.mul_one (mat (frameOf X g) τ)).symm
  · intro s g
    obtain ⟨γ, hγ, e⟩ := (hΛ s).1 s.2
    show F (frameOf X (s * g)) = _
    rw [← lact_frameOf X e, hF γ hγ _ (frameOf_mem_dom X g)]
end GlobalTheory.PeterssonCompare
