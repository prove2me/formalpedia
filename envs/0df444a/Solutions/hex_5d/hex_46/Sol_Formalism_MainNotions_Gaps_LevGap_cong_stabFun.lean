-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.cong_stabFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:23:38.729401+00:00
-- url     : https://prove2.me/submissions/1d5f3ce8-2280-4f05-ba2c-3ab458b42410

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_33.hex_72.Thm_Formalism_MainNotions_Gaps_LevGap_mem_stabGL_of
import Theorems.hex_02.hex_8e.Thm_Formalism_MainNotions_Gaps_LevGap_ld_sub
import Theorems.hex_ca.hex_54.Thm_Formalism_MainNotions_Gaps_LevGap_ld_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
open Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
variable {k : ℕ} (P : Par F E k) (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution {d : ℕ} (hL : P.LbOK d) (hT : P.T ≠ 0) (N : ℕ)
    (hN : ∀ j, (N : E) • (Pi.single j 1 : Fin k → E) ∈ P.Lb)
    (g : GL (Fin k) (E ⊗[F] v.adicCompletion F)) (hg : CongAt v (N * P.T) g)
    (hg' : CongAt v (N * P.T) g⁻¹) : g ∈ stabFun _ (P.fT v) := by
  refine ⟨mem_stabGL_of _ g (fun _ hy => ld_map P v hL hT N hN g hg hy)
    (fun _ hy => ld_map P v hL hT N hN g⁻¹ hg' hy), fun x => ?_⟩
  unfold Par.fT
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact Submodule.mem_sup_left (ld_sub P v hL hT N hN g hg x.2)
end Formalism.MainNotions.Gaps.LevGap
