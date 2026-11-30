-- Prove2me | solution 1 for GlobalTheory.FrobDense.denseRange_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:49:37.498165+00:00
-- url     : https://prove2.me/submissions/60a4ac00-9978-465b-a9aa-cb48249a9d38

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_f4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsForallAbvSubLt
import Definitions.hex_87.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdUnifMulUnitIdl
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Theorems.hex_ef.hex_6b.Thm_GlobalTheory_FrobDense_abv_isNontrivial
import Theorems.hex_52.hex_aa.Thm_GlobalTheory_FrobDense_abv_pairwise
import Theorems.hex_4d.hex_2b.Thm_GlobalTheory_FrobDense_denseRange_inf
import Theorems.hex_2c.hex_97.Thm_GlobalTheory_FrobDense_norm_inf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ee.hex_88.Thm_GlobalTheory_LocalQuad_Approx_abv_inl
import Theorems.hex_14.hex_d8.Thm_GlobalTheory_LocalQuad_Approx_abv_isNontrivial
import Theorems.hex_88.hex_dc.Thm_GlobalTheory_LocalQuad_Approx_abv_pairwise
import Theorems.hex_64.hex_8f.Thm_GlobalTheory_LocalQuad_Approx_exists_forall_abv_sub_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
open Filter Topology
open GlobalTheory GlobalTheory.FrobDense
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.FrobDense
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 E))) :
    DenseRange fun x : E => proj S (algebraMap E (AdeleRing (𝓞 E) E) x) := by
  refine Metric.denseRange_iff.2 fun y ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  choose a ha using fun v : S =>
    Metric.denseRange_iff.1 (HeightOneSpectrum.denseRange_algebraMap E v.1) (y.2 v) _ hε2
  choose b hb using fun w : InfinitePlace E =>
    Metric.denseRange_iff.1 (denseRange_inf w) (y.1 w) _ hε2
  obtain ⟨x, hx⟩ := GlobalTheory.LocalQuad.Approx.exists_forall_abv_sub_lt (abv_isNontrivial S) (abv_pairwise S)
    (Sum.elim a b) hε2
  refine ⟨x, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, dist_pi_lt_iff hε]
  refine ⟨fun w => ?_, fun v => ?_⟩
  · have h1 : w (b w - x) < ε / 2 := hx (Sum.inr w)
    rw [← norm_inf, map_sub, ← dist_eq_norm] at h1
    have h2 := dist_triangle (y.1 w) (algebraMap E _ (b w)) (algebraMap E _ x)
    have h3 := hb w
    change dist (y.1 w) (algebraMap E _ x) < ε
    linarith
  · have h1 : GlobalTheory.LocalQuad.Approx.abv S (Sum.inl v) (a v - x) < ε / 2 := hx (Sum.inl v)
    rw [GlobalTheory.LocalQuad.Approx.abv_inl, map_sub, ← dist_eq_norm] at h1
    have h2 := dist_triangle (y.2 v) (algebraMap E _ (a v)) (algebraMap E _ x)
    have h3 := ha v
    change dist (y.2 v) (algebraMap E _ x) < ε
    linarith
end GlobalTheory.FrobDense
