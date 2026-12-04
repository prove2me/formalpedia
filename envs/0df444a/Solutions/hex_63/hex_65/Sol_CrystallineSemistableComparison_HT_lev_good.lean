-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.lev_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:36:24.630434+00:00
-- url     : https://prove2.me/submissions/30fe1262-bb3e-4411-9128-b161e5669aa4

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_d2.hex_db.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatFinal
import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_2c.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLatticeBoundIntegersStatement
import Definitions.hex_40.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisMemLatticeSubStatement
import Definitions.hex_14.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FontaineLatticeDpowClosedStatement
import Definitions.hex_b6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisPreservesTPowerSpanStatement
import Definitions.hex_02.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisPreservesLatticeSubStatement
import Definitions.hex_ee.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSubReductionMemStatement
import Definitions.hex_31.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelLatticeBaseStatement
import Definitions.hex_bb.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBSurjectiveStatement
import Definitions.hex_8e.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBEqZeroIffTPowDvdStatement
import Definitions.hex_1b.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBAlgebraMapFieldStatement
import Definitions.hex_66.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIdealEqMapStatement
import Definitions.hex_26.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIotaAlgebraMapIntegersStatement
import Definitions.hex_12.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIotaLamEqToBStatement
import Definitions.hex_17.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBGaloisEquivariantStatement
import Definitions.hex_95.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelLamGaloisEquivariantStatement
import Definitions.hex_8b.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisFixesIntegersStatement
import Definitions.hex_1a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisIsDPMorphismStatement
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisFixesFieldStatement
import Definitions.hex_65.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFiltrationSpanTPowStatement
import Definitions.hex_2f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionGaloisAStatement
import Definitions.hex_27.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionGaloisBStatement
import Definitions.hex_a8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionIsDPMorphismStatement
import Definitions.hex_24.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniquePeriodOfCompatibleStatement
import Definitions.hex_d1.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelXiMemIdealAndThetaCompatStatement
import Definitions.hex_29.hex_9d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_LatLink
import Theorems.hex_8f.hex_c6.Thm_CrystallineSemistableComparison_HT_dp_of_char
import Theorems.hex_8b.hex_c0.Thm_P2M_CrystallineSemistableComparison_HT_lev_____b5df73a58b6e
import Theorems.hex_79.hex_88.Thm_CrystallineSemistableComparison_Pb_Lat_pdP_B
import Theorems.hex_56.hex_84.Thm_GlobalTheory_T_level_filtration_span_t_pow
import Theorems.hex_d9.hex_e9.Thm_GlobalTheory_T_level_galois_fixes_field
import Theorems.hex_31.hex_63.Thm_GlobalTheory_T_level_galois_fixes_integers
import Theorems.hex_7b.hex_9a.Thm_GlobalTheory_T_level_galois_isDPMorphism
import Theorems.hex_0c.hex_31.Thm_GlobalTheory_T_level_ideal_eq_map
import Theorems.hex_02.hex_5e.Thm_GlobalTheory_T_level_iota_algebraMap_integers
import Theorems.hex_fd.hex_ce.Thm_GlobalTheory_T_level_iota_lam_eq_toB
import Theorems.hex_a2.hex_9a.Thm_GlobalTheory_T_level_lam_galois_equivariant
import Theorems.hex_93.hex_ec.Thm_GlobalTheory_T_level_lattice_base
import Theorems.hex_d3.hex_05.Thm_GlobalTheory_T_level_toB_algebraMap_field
import Theorems.hex_9d.hex_5d.Thm_GlobalTheory_T_level_toB_eq_zero_iff_t_pow_dvd
import Theorems.hex_dd.hex_72.Thm_GlobalTheory_T_level_toB_galois_equivariant
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_T_level_toB_surjective
import Theorems.hex_b6.hex_98.Thm_P2M_CrystallineSemistableComparison_Pb_Lat_dp___f13ef8ea9b57
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb Pb.Lat
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (h : LevHyp l K M) (k : ℕ) (hk : 1 ≤ k) : (lev h k).Good where
  pos := hk
  lat := GlobalTheory.T.level_lattice_base h k hk
  toB_surj := GlobalTheory.T.level_toB_surjective h k
  toB_ker := GlobalTheory.T.level_toB_eq_zero_iff_t_pow_dvd h k
  toB_K := GlobalTheory.T.level_toB_algebraMap_field h k
  ι_inj := ι_injective (fk l k) (xi0 l) l M
  ι_dp := dp_ι (fk l k) (xi0 l) l M (h.hc k)
  ι_I := rfl
  IB_eq := GlobalTheory.T.level_ideal_eq_map h k
  ι_O := GlobalTheory.T.level_iota_algebraMap_integers h k
  ι_lam := GlobalTheory.T.level_iota_lam_eq_toB h k
  σB_toB := GlobalTheory.T.level_toB_galois_equivariant h k
  σ_ι := lev_σ_ι h k
  σ_lam := GlobalTheory.T.level_lam_galois_equivariant h k
  σ_O := GlobalTheory.T.level_galois_fixes_integers h k
  σ_dp := GlobalTheory.T.level_galois_isDPMorphism h k
  σB_dp g := dp_of_char (K := K) (lev h k).γB (lev h k).γB (lev h k).ι (lev h k).ι ((lev h k).σA g) ((lev h k).σB g)
    (GlobalTheory.T.level_ideal_eq_map h k) (GlobalTheory.T.level_ideal_eq_map h k) (GlobalTheory.T.level_galois_isDPMorphism h k g).1 fun a => (lev_σ_ι h k g a).symm
  σB_K := GlobalTheory.T.level_galois_fixes_field h k
  pdP_B := GlobalTheory.T.level_filtration_span_t_pow h k
end CrystallineSemistableComparison.HT
