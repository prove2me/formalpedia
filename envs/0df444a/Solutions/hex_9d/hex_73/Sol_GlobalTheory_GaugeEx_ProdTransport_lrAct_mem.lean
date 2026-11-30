-- Prove2me | solution 1 for GlobalTheory.GaugeEx.ProdTransport.lrAct_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:23:31.330025+00:00
-- url     : https://prove2.me/submissions/fab1bd17-87c1-44b3-a0f5-c95672024cfc

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRestrictedProductTupleMeasureMapLeftRightActio

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.ProdTransport
variable {S : Type} [CommRing S] {n M : ℕ}
namespace GlobalTheory.GaugeEx.ProdTransport
theorem _root_.solution (A : AddSubmonoid S) (hA : ∀ y ∈ A, ∀ z ∈ A, y * z ∈ A)
    (g : Matrix (Fin M) (Fin M) S) (γ : Matrix (Fin n) (Fin n) S) (hg : ∀ i j, g i j ∈ A)
    (hγ : ∀ i j, γ i j ∈ A) (X : Fin n → Fin M → S) (hX : ∀ a i, X a i ∈ A) (a : Fin n) (i : Fin M) :
    lrAct g γ X a i ∈ A := by
  change ∑ j, g i j * ∑ c, X c j * γ c a ∈ A
  exact A.sum_mem fun _ _ => hA _ (hg _ _) _ (A.sum_mem fun _ _ => hA _ (hX _ _) _ (hγ _ _))
end GlobalTheory.GaugeEx.ProdTransport
