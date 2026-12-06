-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LThBdd.nb_mem_KAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:29:28.620486+00:00
-- url     : https://prove2.me/submissions/d24ceadf-d610-45f6-9031-42d34b1a1fd5

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_42.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LThBddB
import Theorems.hex_98.hex_b9.Thm_PositivityTheory_Rg_Rsw_L_LThBdd_nb_mem_atPts
import Theorems.hex_99.hex_1d.Thm_PositivityTheory_Rg_Rsw_L_LThBdd_block_matrix_entry_property
import Theorems.hex_5a.hex_7b.Thm_PositivityTheory_Rg_Rsw_L_LThBdd_mem_K_of_atPts
import Theorems.hex_96.hex_40.Thm_PositivityTheory_Rg_Rsw_L_LThBdd_stab_of_entries
import Theorems.hex_e2.hex_6c.Thm_PositivityTheory_Rg_Rsw_L_LThBdd_nb_neg_mul
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LThBdd
variable {D : D7} {n : ℕ}
namespace PositivityTheory.Rg.Rsw.L.LThBdd
theorem _root_.solution {nb : hermA D n → G D n} (hnb : IsNMap nb) {v : Pl D} (o : hermA D n) (ho : IntAt v o) :
    nb o ∈ KAt D n v := by
  have ha := nb_mem_atPts hnb o ho.1 ho.2.1
  have h1 : ∀ i j, cv D v ((1 : Mx D n n) i j) ∈ intLoc D.host.F D.host.E v := fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    · rw [map_one]; exact one_mem _
    · rw [map_zero]; exact zero_mem _
  have h0 : ∀ i j, cv D v ((0 : Mx D n n) i j) ∈ intLoc D.host.F D.host.E v := fun i j => by
    rw [Matrix.zero_apply, map_zero]; exact zero_mem _
  have hinv : (nb o)⁻¹ = nb (-o) := (eq_inv_of_mul_eq_one_left (nb_neg_mul hnb o)).symm
  have hst := stab_of_entries (v := v) (nb o)
    (by rw [hnb o]; exact block_matrix_entry_property (fun a => cv D v a ∈ intLoc D.host.F D.host.E v) h1 ho.2.2 h0 h1)
    (by
      rw [hinv, hnb (-o)]
      exact block_matrix_entry_property (fun a => cv D v a ∈ intLoc D.host.F D.host.E v) h1
        (fun i j => by rw [AddSubgroup.coe_neg, Matrix.neg_apply, map_neg]; exact neg_mem (ho.2.2 i j)) h0 h1)
  exact Subgroup.mem_inf.2 ⟨mem_K_of_atPts ha hst, ha⟩
end PositivityTheory.Rg.Rsw.L.LThBdd
