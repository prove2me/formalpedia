-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.q_lattice_slope
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:48.764991+00:00
-- url     : https://prove2.me/submissions/40af6e59-e6c0-4307-947d-5e19cc1dde3a

import Mathlib
import Definitions.hex_75.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MemDualCrdLat
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_87.hex_03.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PZBasis
import Definitions.hex_2d.hex_11.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColumnLatticeExactSlope
import Theorems.hex_2c.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_bc_mu
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_9b.hex_d5.Thm_Formalism_BasicNotions_D7_X_posDef
import Theorems.hex_75.hex_73.Thm_Formalism_BasicNotions_Ranks_N_zero
import Theorems.hex_97.hex_06.Thm_Formalism_BasicNotions_Spaces_X_posDef
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_ed.hex_af.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_eLat_mu
import Theorems.hex_1b.hex_d2.Thm_Formalism_MainNotions_flipTwoThree_columnHypotheses
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.Herm Formalism.L2.Geo.Def.G1
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) : QSlope D := by
  intro u CV c τ
  have H := columnHypotheses D u
  haveI := H.tcE
  have hn : 0 < (D.sp.X 0).rank := by rw [H.rank]; exact H.npos
  letI : Algebra D.host.E D.what₂.LL := (CV.rho τ).toAlgebra
  have h1 := bc_mu D.sp.cm (D.sp.X 0) (D.sp.X_sig 0) (D.X_posDef 0 (Nat.zero_le _)) hn (CV.Q c τ) (CV.Q_good c τ)
    (by rw [Fintype.card_congr (CV.eQ c τ), Fintype.card_fin, H.rank]) (CV.bc c τ) (CV.bc_smul c τ) (D.clsLat u 0 c) (H.lat c)
    (CV.bc_L c τ) (CV.bc_norm c τ)
  have hT : (Tu D u) ^ (2 * D.R.f) ≠ 0 := pow_ne_zero _ H.Tpos.ne'
  rw [h1, eLat_mu D.sp.cm (D.sp.X 0) (D.sp.X_sig 0) (D.X_posDef 0 (Nat.zero_le _)) hn _ (H.lat c) _ hT (CV.latT c), H.deg, H.rank,
    Ranks.N_zero]
  have hf : (0 : ℝ) < (D.R.f : ℝ) := by
    have : 0 < 2 * D.R.f := by rw [← H.deg]; exact Module.finrank_pos
    exact_mod_cast (by omega : 0 < D.R.f)
  have hk : (0 : ℝ) < (D.R.k : ℝ) := by exact_mod_cast columnCount_pos D
  push_cast
  rw [Real.log_pow]
  push_cast
  field_simp
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
