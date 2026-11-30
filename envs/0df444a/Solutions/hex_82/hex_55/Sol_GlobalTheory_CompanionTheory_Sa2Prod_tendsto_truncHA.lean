-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Sa2Prod.tendsto_truncHA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:44:48.979974+00:00
-- url     : https://prove2.me/submissions/7b8878b7-fd9b-4338-a6b3-5e05a57d6dd9

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Theorems.hex_95.hex_33.Thm_GlobalTheory_CompanionTheory_Sa2Prod_tendsto_trunc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Sa2Prod
open GlobalTheory.Published.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.Sa2Prod
theorem _root_.solution (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (d : Finset (HeightOneSpectrum (𝓞 F)) → AF F)
    (hd : ∀ T, IsPlacesIdem (Finset.univ : Finset (InfinitePlace F)) T (d T))
    (hi : ∀ T, algebraMap (AF F) (AF F ⊗[F] E) (d T) * algebraMap (AF F) (AF F ⊗[F] E) (d T) =
      algebraMap (AF F) (AF F ⊗[F] E) (d T)) (g : HA (AF F) σ J) :
    Tendsto (fun T => truncHA σ J (hi T) g) atTop (nhds g) := by
  let g' : HR (AF F) σ J := g
  have h1 := tendsto_trunc (E := E) d hd (g'.1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E))
  have h2 := tendsto_trunc (E := E) d hd ((g'.1)⁻¹ : GL (Fin M) (AF F ⊗[F] E)).val
  have h3 : Tendsto (fun T => truncGL (hi T) g'.1) atTop (nhds g'.1) := by
    refine Units.isEmbedding_embedProduct.tendsto_nhds_iff.2 ?_
    exact h1.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp h2)
  exact tendsto_subtype_rng.2 h3
end GlobalTheory.CompanionTheory.Sa2Prod
