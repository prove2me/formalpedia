-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Inst.maj_lact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:28:49.324899+00:00
-- url     : https://prove2.me/submissions/0f8f0a26-ae0c-4c94-a980-92bcab4b2e55

import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_88.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ModeHalfStatementPfC
import Definitions.hex_61.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfA
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_ae.hex_fe.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMajorantFlags
import Definitions.hex_80.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlagSpanBounds
import Definitions.hex_c3.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ModeHalfStatementPfB
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Theorems.hex_64.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_emb_mulVec
import Theorems.hex_ba.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_dom
import Theorems.hex_3c.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_CompactEntryBounds_hermC_stab
import Theorems.hex_5a.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_maj_transfer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst
open NumberField ReciprocityTheory.ChartRestriction.G.FD Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Inst
theorem _root_.solution (X : Data E r) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) {x : Frame X.Ψ r} (hx : x ∈ X.dom)
    (τ : X.Ψ) (v : Fin r → E) :
    X.maj (lact γ x) τ (Data.emb τ.1 v) =
      X.maj x τ (Data.emb τ.1 (((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ v)) := by
  have hy := ReciprocityTheory.ChartRestriction.G.AR.Up.KU.lact_dom X hγ hx
  set g := (γ : Matrix (Fin r) (Fin r) E).map τ.1 with hg
  set g' := ((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 with hg'
  have hgg' : ∀ w, g *ᵥ (g' *ᵥ w) = w := by
    intro w
    rw [mulVec_mulVec, hg, hg', ← Matrix.map_mul, Units.mul_inv, Matrix.map_one τ.1 τ.1.map_zero τ.1.map_one,
      one_mulVec]
  have hiso : ∀ u w, hermC τ.1 X.Gm (g *ᵥ u) (g *ᵥ w) = hermC τ.1 X.Gm u w :=
    fun u w => ReciprocityTheory.ChartRestriction.G.FD.CompactEntryBounds.hermC_stab X (X.Γ_stab γ hγ).1 τ.1 u w
  have hcol : ∀ c, X.colP (lact γ x) τ c = g *ᵥ X.colP x τ c := by
    intro c
    funext i
    rfl
  have H1 : ∀ c, ∃ K : Fin X.p0 → ℂ, g *ᵥ X.colP x τ c = ∑ a, K a • X.colP (lact γ x) τ a := by
    intro c
    classical
    refine ⟨Pi.single c 1, ?_⟩
    rw [Finset.sum_eq_single c (fun a _ ha => by rw [Pi.single_eq_of_ne ha, zero_smul])
      (fun h => absurd (Finset.mem_univ c) h), Pi.single_eq_same, one_smul, hcol]
  have H2 : ∀ a, ∃ L : Fin X.p0 → ℂ, X.colP (lact γ x) τ a = ∑ c, L c • (g *ᵥ X.colP x τ c) := by
    intro a
    classical
    refine ⟨Pi.single a 1, ?_⟩
    rw [Finset.sum_eq_single a (fun c _ hc => by rw [Pi.single_eq_of_ne hc, zero_smul])
      (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, one_smul, hcol]
  rw [ReciprocityTheory.ChartRestriction.G.FD.MajorantConjugateTransfer.maj_transfer X hx hy τ g g' hgg' hiso H1 H2, hg', emb_mulVec]
end ReciprocityTheory.ChartRestriction.G.AR.Inst
