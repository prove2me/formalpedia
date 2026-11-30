-- Prove2me | solution 1 for GlobalTheory.SplitRowProbe.embIn_xor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:57:48.821231+00:00
-- url     : https://prove2.me/submissions/ee0eb18a-3448-4428-8abf-48558ce59e83

import Mathlib
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLetterOfLocalEmbedding
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_ca.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateDualCrystalline_c05f7fbdc389ae58
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_SplitRowIffOfIsEmpty
import Theorems.hex_55.hex_01.Thm_GlobalTheory_SplitRowProbe_halfType_xor
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_2f.hex_02.Thm_GlobalTheory_HTW_exists_letter_of_local_embedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.FrobeniusOrbits GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes
open GlobalTheory GlobalTheory.SplitRowProbe
variable (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E))
  (hw : w ∈ placesOver D.host.E (D.nd.l i))
namespace GlobalTheory.SplitRowProbe
theorem _root_.solution (τ : Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] Br.LL D.nbr i w hw) :
    Xor' (EmbIn (N := D.nd) D.nbr i true w hw τ) (EmbIn (N := D.nd) D.nbr i false w hw τ) := by
  obtain ⟨g, key, -⟩ := GlobalTheory.HTW.exists_letter_of_local_embedding D i w hw τ
  have hemb : ∀ x, D.what₂.embLL (D.embE (D.host.sigmaOf g x)) = D.host.emb g x := fun x =>
    DFunLike.congr_fun D.embE_φ₀ (D.host.sigmaOf g x)
  have main : ∀ s, EmbIn (N := D.nd) D.nbr i s w hw τ ↔ D.host.emb g ∈ halfType D.host s := by
    intro s
    constructor
    · rintro ⟨-, φ, hφ, h⟩
      have : D.host.emb g = φ := RingHom.ext fun x => by
        rw [← hemb x]
        exact h x _ (key x).symm
      exact this ▸ hφ
    · intro hg
      refine ⟨fun x => ⟨_, (key x).symm⟩, D.host.emb g, hg, fun x y hy => ?_⟩
      have hy' : y = D.embE (D.host.sigmaOf g x) :=
        (D.nd.embK i).injective ((Br.toLLK (D.nbr i w hw)).injective (hy.trans (key x)))
      rw [hy', hemb]
  rw [main, main]
  exact halfType_xor D.host _
end GlobalTheory.SplitRowProbe
