-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.FiC_nrm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:31:15.008161+00:00
-- url     : https://prove2.me/submissions/c904f61a-8a5b-44ac-949f-38f803977634

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
import Theorems.hex_79.hex_d2.Thm_Formalism_MainNotions_G_CmpJ_res_nrmA
import Theorems.hex_e8.hex_e0.Thm_Formalism_MainNotions_G_CmpJ_nrmA_mem_AdForms
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau]
variable {S : StepLevel F E σ J T f bad} {emb : Tau → E →+* ℂ} {c : ℤ}
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (hn : 0 < n) (X : DetTw S emb c) (lam : Tau → DomWeight n) {cls : Type}
    (yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F)) (φ : cls → Frames (gramC J emb) → ℂ) :
    nrm X yc φ ∈ FiC S emb lam yc ↔ φ ∈ FiC S emb (fun τ => shW (lam τ) c) yc := by
  unfold FiC
  constructor
  · rintro ⟨g', hg', h⟩
    refine ⟨(nrmA X).symm g', (nrmA_mem_AdForms hn X lam _).1 (by rw [LinearEquiv.apply_symm_apply]; exact hg'), ?_⟩
    apply (nrm X yc).injective
    rw [← res_nrmA, LinearEquiv.apply_symm_apply]
    exact h
  · rintro ⟨g, hg, rfl⟩
    exact ⟨nrmA X g, (nrmA_mem_AdForms hn X lam g).2 hg, res_nrmA X yc g⟩
end Formalism.MainNotions.G.CmpJ
