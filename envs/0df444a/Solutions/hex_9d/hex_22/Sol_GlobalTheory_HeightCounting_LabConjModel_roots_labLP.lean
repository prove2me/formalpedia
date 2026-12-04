-- Prove2me | solution 1 for GlobalTheory.HeightCounting.LabConjModel.roots_labLP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:20:12.926324+00:00
-- url     : https://prove2.me/submissions/ec42f482-59c1-41a3-858f-57626d66107c

import Mathlib
import Definitions.hex_a5.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LabConj
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonempty
import Definitions.hex_c0.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LpUnrNegOneSpec
import Definitions.hex_f6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPlacesOverOfIsConjPl
import Theorems.hex_ff.hex_bc.Thm_GlobalTheory_HeightCounting_LabConjModel_mem_Ine_of_transport
import Theorems.hex_a0.hex_90.Thm_GlobalTheory_HeightCounting_LabConjModel_mem_placesOver_of_isConjPl
import Theorems.hex_f7.hex_32.Thm_GlobalTheory_TameLabels_normV_eq_of_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.LabConjModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host NumberField IsDedekindDomain Polynomial
open GlobalTheory.WeilDeligne Pointwise
namespace GlobalTheory.HeightCounting.LabConjModel
theorem _root_.solution {D : D7} {T : GlobalTheory.RowTie.WDTie D.nd D.naut} (hL : LabConj D T) (k v) (w : PlE D.host)
    (hw : IsConjPl D.host (D.naut.plGw k v) w) : ∃ (c : D.nd.Om ≃+* D.nd.Om) (γ : G D.host.E D.nd.Om),
      γ ∈ Ine (F := D.host.E) (D.nd.plOm.1 w) ∧ (∀ x, γ (c x) = c (D.ntypes.tg k v x)) ∧ ∀ a : D.naut.LP w,
      haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
      (Formalism.CyclotomicNorms.rootsBar (D.naut.items₂ k w a)).map (D.ntypes.teichC k) = (T.e w a).tameEig γ := by
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  obtain ⟨c, γ, -, h2, h3, h4⟩ := hL k v w hw
  have hγ := mem_Ine_of_transport c h2 h3 (D.ntypes.tg_mem k v)
  refine ⟨c, γ, hγ, h3, fun a => ?_⟩
  rw [h4 a]
  exact WD.map_rootsBar_lab ⟨GlobalTheory.TameLabels.normV_eq_of_split (D.host.g_prime k) (D.nd.g_split k)
    (mem_placesOver_of_isConjPl hw (D.naut.plGw_over k v)), hγ, D.ntypes.teichC_inj k⟩ _
end GlobalTheory.HeightCounting.LabConjModel
