-- Prove2me | solution 1 for DifferentiableLines.Cpt.valR_eq_gm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:36:11.934969+00:00
-- url     : https://prove2.me/submissions/f1664a74-308a-4777-b1ba-74b3728ec6b2

import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_CompactSpaceOfIsProper
import Theorems.hex_99.hex_45.Thm_DifferentiableLines_Cpt_gm_res
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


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
open DifferentiableLines DifferentiableLines.Cpt
open AlgebraicGeometry CategoryTheory Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Points
variable {B : Type} (𝒰 : Ultrafilter B)
variable {X : Scheme.{0}} (e : B → (Sp ℂ ⟶ X))
namespace DifferentiableLines.Cpt
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) (h : ∀ᶠ b in (𝒰 : Filter B), ⊤ ≤ e b ⁻¹ᵁ U)
    (z : Sp (K 𝒰) ⟶ X) (hz : ⊤ ≤ z ⁻¹ᵁ U) (H : ∀ f, valR z U f = gm 𝒰 e U f) (W : X.Opens) (hW : ⊤ ≤ z ⁻¹ᵁ W) :
    (∀ᶠ b in (𝒰 : Filter B), ⊤ ≤ e b ⁻¹ᵁ W) ∧ ∀ f, valR z W f = gm 𝒰 e W f := by
  obtain ⟨g, hgW, hg⟩ := hU.exists_basicOpen_le (V := W) ⟨_, (le_preimage_iff z W).1 hW⟩
    ((le_preimage_iff z U).1 hz)
  have hzg : ⊤ ≤ z ⁻¹ᵁ X.basicOpen g := (le_preimage_iff z _).2 hg
  have hu : gm 𝒰 e U g ≠ 0 := H g ▸ ((le_preimage_basicOpen_iff z hz g).1 hzg).ne_zero
  have hne : ∀ᶠ b in (𝒰 : Filter B), ¬ valR (e b) U g = 0 :=
    Ultrafilter.eventually_not.2 fun h0 => hu (Germ.coe_eq.2 h0)
  have hb : ∀ᶠ b in (𝒰 : Filter B), ⊤ ≤ e b ⁻¹ᵁ X.basicOpen g := by
    filter_upwards [h, hne] with b h1 h2 using (le_preimage_basicOpen_iff _ h1 g).2 (IsUnit.mk0 _ h2)
  refine ⟨hb.mono fun b => le_preimage_mono _ hgW, fun f => ?_⟩
  have := hU.isLocalization_basicOpen g
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g ((X.presheaf.map (homOfLE hgW).op).hom f)
  have ha' : (X.presheaf.map (homOfLE hgW).op).hom f *
      (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom g ^ n =
      (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom a := ha
  have e₁ := congrArg (valR z _) ha'
  rw [valR_mul _ _ hzg, valR_pow _ _ hzg, valR_res _ _ hzg, valR_res _ _ hzg, valR_res _ _ hzg, H, H] at e₁
  have e₂ := congrArg (gmHom 𝒰 e _ hb) ha'
  rw [map_mul, map_pow] at e₂
  change gm 𝒰 e _ _ * gm 𝒰 e _ _ ^ n = gm 𝒰 e _ _ at e₂
  rw [gm_res 𝒰 e _ hb, gm_res 𝒰 e _ hb, gm_res 𝒰 e _ hb] at e₂
  exact mul_right_cancel₀ (pow_ne_zero n hu) (e₁.trans e₂.symm)
end DifferentiableLines.Cpt
