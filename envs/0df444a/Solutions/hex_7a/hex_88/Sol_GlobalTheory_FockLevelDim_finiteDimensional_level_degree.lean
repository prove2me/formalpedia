-- Prove2me | solution 1 for GlobalTheory.FockLevelDim.finiteDimensional_level_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:45:41.479592+00:00
-- url     : https://prove2.me/submissions/fa8dcfc5-24dc-4f07-aa15-e1453659cfc1

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousIsotropicSandwichMeanTranslation
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDimensionalThetaFunctionsLevelFockDegree
import Theorems.hex_a0.hex_6b.Thm_GlobalTheory_FockLevelDim_exists_fg_of_words
import Theorems.hex_27.hex_0d.Thm_GlobalTheory_FockLevelDim_fg_vacua
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_f9.hex_d4.Thm_GlobalTheory_DatumFock_exists_annihLin
import Theorems.hex_97.hex_e3.Thm_GlobalTheory_FockIndep_annih_theta
import Theorems.hex_21.hex_16.Thm_GlobalTheory_Grow_ModGrowth_of_le
import Theorems.hex_5e.hex_d5.Thm_GlobalTheory_Grow_RapidDec_of_le
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open GlobalTheory GlobalTheory.FockLevelDim
namespace GlobalTheory.FockLevelDim
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : RealMat S) (sT : RealMat T), IsStdChar D ψ (-1) → IsInfFam θ → (∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) → (∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) → ∀ (U : AddSubgroup (WO S T)), IsOpen (U : Set (WO S T)) → ∀ N : ℕ, FiniteDimensional ℂ (Submodule.span ℂ {f : WO S T → ℂ | IsThetaFunO ψ S T f ∧ (∀ u ∈ U, u.map (infPart D) = 0 → heisO ψ S T u f = f) ∧ ∀ l : List (D.what₂.Tau × Matrix (Fin T.rank) (Fin S.rank) ℂ), l.length = N → l.foldr (fun p f => annih (heisO ψ S T) θ p.1 (cplxO (sS p.1) (sT p.1)) p.2 f) f = 0}) := by
  intro D ψ θ S T sS sT hψ hθ _ _ U hU N
  let b := Module.finBasis ℝ (Fin T.rank → Fin S.rank → ℂ)
  let e : D.what₂.Tau × Fin (Module.finrank ℝ (Fin T.rank → Fin S.rank → ℂ)) →
    D.what₂.Tau × Matrix (Fin T.rank) (Fin S.rank) ℂ := fun i => (i.1, b i.2)
  choose A hA hA' using fun p : D.what₂.Tau × Matrix (Fin T.rank) (Fin S.rank) ℂ =>
    GlobalTheory.DatumFock.exists_annihLin hψ.1.1 hθ S T p.1 (cplxO (sS p.1) (sT p.1)) p.2
  obtain ⟨V, hV, h⟩ := exists_fg_of_words (levelSub ψ S T U) (fun i => A (e i))
    (fun i f => annih (heisO ψ S T) θ (e i).1 (cplxO (sS (e i).1) (sT (e i).1)) (e i).2 f)
    (fun i f hf => hA' _ f hf.1)
    (fun i f hf => ⟨GlobalTheory.FockIndep.annih_theta hψ hθ _ _ _ hf.1, fun u hu h0 => by
      rw [← hA' _ f hf.1, ← hA _ u h0, hf.2 u hu h0]⟩)
    (fg_vacua (sS := sS) (sT := sT) hψ hθ b hU _ inf_le_left fun f hf τ k =>
      (hA' (e (τ, k)) f hf.1.1).symm.trans (congrFun (LinearMap.mem_ker.1 hf.2) (τ, k))) N
  refine Module.Finite.iff_fg.2 (hV.of_le (Submodule.span_le.2 fun f hf => h f ⟨hf.1, hf.2.1⟩ fun l hl => ?_))
  have := hf.2.2 (l.map e) (by rw [List.length_map, hl])
  rwa [List.foldr_map] at this
end GlobalTheory.FockLevelDim
