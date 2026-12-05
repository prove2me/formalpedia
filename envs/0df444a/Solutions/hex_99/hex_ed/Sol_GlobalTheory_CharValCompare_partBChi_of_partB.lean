-- Prove2me | solution 1 for GlobalTheory.CharValCompare.partBChi_of_partB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:48:50.315802+00:00
-- url     : https://prove2.me/submissions/c93bf507-6974-472f-afd5-436133e2d90d

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Theorems.hex_82.hex_dc.Thm_GlobalTheory_CharValCompare_pull_pull
import Theorems.hex_76.hex_80.Thm_GlobalTheory_CharValCompare_pull_one
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_CharValCompare_mem_pushP
import Theorems.hex_de.hex_de.Thm_GlobalTheory_CharValCompare_mem_localization_pullback
import Theorems.hex_6d.hex_41.Thm_GlobalTheory_CharValCompare_desc_sig
import Theorems.hex_8e.hex_48.Thm_GlobalTheory_CharValCompare_unit_iff
import Theorems.hex_46.hex_b2.Thm_GlobalTheory_CharValCompare_normOne_pull
import Theorems.hex_64.hex_8d.Thm_GlobalTheory_CharValCompare_char_det_rank_one_lattice
import Theorems.hex_40.hex_9f.Thm_GlobalTheory_CharValCompare_chiFac_eq
import Theorems.hex_33.hex_a6.Thm_P2M_GlobalTheory_CharValCompare_sig_chiDet__2e04e3e67ea2
import Theorems.hex_b2.hex_3c.Thm_GlobalTheory_CharValCompare_T_mem
import Theorems.hex_ee.hex_4a.Thm_GlobalTheory_CharValCompare_detUnit_of_stdOver
import Theorems.hex_ac.hex_49.Thm_GlobalTheory_CharValCompare_unit_chiF
import Theorems.hex_19.hex_78.Thm_GlobalTheory_CharValCompare_exists_frames
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_e8.hex_5b.Thm_GlobalTheory_CharValCompare_ordDet_of_std
import Theorems.hex_31.hex_ac.Thm_GlobalTheory_CharValCompare_self_dual_rank_one_lattice
import Theorems.hex_59.hex_f5.Thm_GlobalTheory_CharValCompare_standard_rank_one_lattice_of_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7} {Z : Dat} {s : Seam D Z.X} {χ : TaylorLogMetric.IdE D → ℂ}
  {sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)} {S : Set ℕ}
  {mu : Tup Z.X.F Z.X.E Z.X.K S} {cst : LocCst Z.X (rowSG Z.Pr sel mu)}
namespace GlobalTheory.CharValCompare
theorem _root_.solution (hZ : Z.Ok) (hs : s.Ok) (hK : CharacterValuation.ChiInK s χ) {u : Z.Pr.Word} (h : ScalarCharacterTwist.PartB s χ sel mu cst u)
    (w : HeightOneSpectrum (𝓞 Z.X.K)) (hw : ((Z.Pr.T u : ℕ) : 𝓞 Z.X.K) ∈ w.asIdeal) : CharacterValuation.PartBChi Z s χ u w := by
  have core : ∀ (n : ℕ) (N : Submodule (𝓞 Z.X.E) (Sp Z.X.E n)), IsSdLat N → ScalarCharacterTwist.DetUnitAt (Z.Pr.vT u) N →
      CharacterValuation.UnitAt w (CharacterValuation.chiDet s χ N) := fun n N hN hd => by
    obtain ⟨fr, hf⟩ := exists_frames (rowSG Z.Pr sel mu) hN
    have := (h w hw ⟨0, lt_of_lt_of_le two_pos Z.R.two_le_m⟩ n N fr hN hf hd).1
    rwa [sig_chiDet' hs hK hN, unit_iff] at this
  refine ⟨fun I hI hT => ?_, fun n N hN hd => core n N hN (detUnit_of_stdOver hZ hd), fun a b N N' _ _ hN hN' hd hd' => ?_⟩
  · have := core 1 _ (self_dual_rank_one_lattice (normOne_pull hs hI)) fun P hP => ordDet_of_std (standard_rank_one_lattice_of_local (by
      ext x
      rw [mem_localization_pullback, hT _ (by rw [mem_pushP, map_natCast]; exact T_mem hZ hP), ← mem_localization_pullback, pull_one]))
    rwa [char_det_rank_one_lattice, pull_pull] at this
  · rw [CharacterValuation.chiFK, chiFac_eq hs hK hN hN', desc_sig]
    exact unit_chiF (core a N hN (detUnit_of_stdOver hZ hd)) (core b N' hN' (detUnit_of_stdOver hZ hd')) _ _
end GlobalTheory.CharValCompare
