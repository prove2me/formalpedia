-- Prove2me | solution 1 for GlobalTheory.Dict.TieModel.span_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:13:00.832639+00:00
-- url     : https://prove2.me/submissions/f5375d6f-6f3e-4980-a8cf-4934a22e009d

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_2b.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_CoeffCongFactor
import Theorems.hex_2b.hex_c7.Thm_GlobalTheory_SW_Lev_cop_ne_zero
import Theorems.hex_9f.hex_c7.Thm_GlobalTheory_SW_Lev_mem_of_loc
import Theorems.hex_c0.hex_0c.Thm_GlobalTheory_SW_Lev_nakayama
import Theorems.hex_85.hex_50.Thm_GlobalTheory_SW_Lev_smul_map_mem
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
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open GlobalTheory.SW.Lev
open Formalism.L2.Pj
open scoped Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.TieModel
noncomputable section
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.Dict.TieModel
theorem _root_.solution {r : ℕ} {M : Type} [AddCommGroup M] [Module (𝓞 E) M] [Module.Finite (𝓞 E) M]
    [Module.Projective (𝓞 E) M] (hM : Module.finrank (𝓞 E) M = r) {𝔞 : Ideal (𝓞 E)}
    {L : Submodule (𝓞 E) (Fin r → E)} (hL : L.FG) (hsp : Submodule.span E (L : Set (Fin r → E)) = ⊤)
    {δ : M →ₗ[𝓞 E] (Fin r → E)} (hδ : ∀ a, δ a ∈ L) (hon : L ≤ LinearMap.range δ ⊔ 𝔞 • L)
    {S : Submodule (𝓞 E) M} (h : L ≤ loc 𝔞 (S.map δ ⊔ 𝔞 • L)) : S ⊔ 𝔞 • ⊤ = ⊤ := by
  by_cases ht : 𝔞 = ⊤
  · simp [ht]
  obtain ⟨s, hs, hN⟩ := nakayama hL hon
  have hs0 : (s : E) ≠ 0 := by simpa using cop_ne_zero ht hs
  have hinj : Function.Injective δ := by
    have h1 : Submodule.span E (LinearMap.range δ : Set (Fin r → E)) = ⊤ := by
      rw [eq_top_iff, ← hsp, Submodule.span_le]
      exact fun v hv => (Submodule.smul_mem_iff _ hs0).1 (Submodule.subset_span (hN v hv))
    have h2 : r ≤ Module.finrank (𝓞 E) (LinearMap.range δ) := by
      obtain ⟨b, hb, hs', hli⟩ := exists_linearIndependent E (LinearMap.range δ : Set (Fin r → E))
      have c : Cardinal.mk b = r := by
        rw [← rank_span_set hli, hs', h1, rank_top]; simp
      have li : LinearIndependent (𝓞 E) (fun x : b => (⟨x, hb x.2⟩ : LinearMap.range δ)) :=
        LinearIndependent.of_comp (LinearMap.range δ).subtype (hli.restrict_scalars' (𝓞 E))
      have := li.cardinal_le_rank
      rw [c, ← Module.finrank_eq_rank] at this
      exact_mod_cast this
    have h3 := Submodule.finrank_quotient_add_finrank (LinearMap.ker δ)
    rw [δ.quotKerEquivRange.finrank_eq, hM] at h3
    have h4 : Module.finrank (𝓞 E) (LinearMap.ker δ) = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.1 h4
  rw [eq_top_iff]
  intro a _
  obtain ⟨t, ht, h1⟩ := h (hδ a)
  refine mem_of_loc (L := ⊤) trivial le_sup_right ⟨s * t, cop_mul hs ht, ?_⟩
  have h2 : δ ((s * t) • a) ∈ (S ⊔ 𝔞 • ⊤).map δ := by
    obtain ⟨u, hu, w, hw, e⟩ := Submodule.mem_sup.1 h1
    rw [map_smul, mul_smul, ← e, smul_add, Submodule.map_sup, Submodule.map_smul'', ← LinearMap.range_eq_map]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ hu) (smul_map_mem LinearMap.id hN hw)
  obtain ⟨b, hb, e⟩ := h2
  exact hinj e ▸ hb
end GlobalTheory.Dict.TieModel
