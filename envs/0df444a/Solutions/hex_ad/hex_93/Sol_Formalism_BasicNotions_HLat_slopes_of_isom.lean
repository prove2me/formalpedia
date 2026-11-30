-- Prove2me | solution 1 for Formalism.BasicNotions.HLat.slopes_of_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:34:16.487979+00:00
-- url     : https://prove2.me/submissions/ffa5dac7-989d-4446-a6f8-33bb85fd431e

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_00.hex_99.Thm_Formalism_HN_lattice_rerealization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
namespace HLat
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] (A B : HLat K)
    (ψ : A.V →ₗ[K] B.V) (hA : ∀ v, IsUnit (A.X v).det) (hB : ∀ v, IsUnit (B.X v).det)
    (hψ : Function.Injective ψ)
    (hn : ∀ v x, Formalism.HermitianLatticesTheory.normAt A.b A.X v x = Formalism.HermitianLatticesTheory.normAt B.b B.X v (ψ x))
    (hfg : A.L.FG) (hL : A.L.map (ψ.restrictScalars (𝓞 K)) = B.L) :
    A.mu = B.mu ∧ A.muMax = B.muMax ∧ A.muMin = B.muMin ∧ A.lcv = B.lcv ∧ A.rank = B.rank := by
  obtain ⟨h0, -, h1, h2, h3, -, -⟩ := Formalism.HN.lattice_rerealization K A.V A.ι B.V B.ι A.b A.X B.b B.X ψ hA hB hψ
    (fun v x => (hn v x).symm) A.L hfg
  rw [hL] at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold HLat.mu Formalism.HN.muDef; rw [h1]
  · unfold HLat.muMax Formalism.HN.muMaxDef; rw [h2]
  · unfold HLat.muMin Formalism.HN.muMinDef; rw [h3]
  · unfold HLat.lcv; rw [h0]
  · unfold HLat.rank Formalism.HN.rkK
    have hs : Submodule.span K (B.L : Set B.V) = (Submodule.span K (A.L : Set A.V)).map ψ := by
      rw [← hL, Submodule.map_coe, ← Submodule.span_image]
      rfl
    rw [hs]
    exact (Submodule.equivMapOfInjective ψ hψ _).finrank_eq
end HLat
end Formalism.BasicNotions
