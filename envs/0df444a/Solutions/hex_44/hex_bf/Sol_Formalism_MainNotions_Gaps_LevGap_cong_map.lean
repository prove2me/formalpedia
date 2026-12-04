-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.cong_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:01:13.365151+00:00
-- url     : https://prove2.me/submissions/29e7e5c3-beb3-4ea9-8e28-8995d1c6f97f

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_2e.hex_09.Thm_Formalism_MainNotions_Gaps_LevGap_smul_mem_lat
import Theorems.hex_58.hex_12.Thm_Formalism_MainNotions_Gaps_LevGap_cong_sub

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
variable (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (Λ : Submodule (𝓞 E) (n → E)) (N : ℕ)
    (hN : ∀ j, (N : E) • (Pi.single j 1 : n → E) ∈ Λ) (hint : ∀ x ∈ Λ, ∀ i, x i ∈ intOE E)
    (g : GL n (E ⊗[F] v.adicCompletion F)) (hg : CongAt v N g)
    {y : n → E ⊗[F] v.adicCompletion F}
    (hy : y ∈ latS (F := F) (v.adicCompletion F) (intV E v) Λ) :
    (g : Matrix n n (E ⊗[F] v.adicCompletion F)) *ᵥ y ∈
      latS (F := F) (v.adicCompletion F) (intV E v) Λ := by
  obtain ⟨z, hz, he⟩ := cong_sub v Λ N 1 hN hint g (by rwa [mul_one]) hy
  have h : (g : Matrix n n (E ⊗[F] v.adicCompletion F)) *ᵥ y =
      y + ((1 : ℕ) : E ⊗[F] v.adicCompletion F) • z := by rw [← he]; abel
  rw [h]
  exact add_mem hy (smul_mem_lat v _ (natCast_mem _ 1) hz)
end Formalism.MainNotions.Gaps.LevGap
