-- Prove2me | solution 1 for GlobalTheory.LocM.exists_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:51:25.159363+00:00
-- url     : https://prove2.me/submissions/638c2560-b34b-461e-8036-9201b79e98f1

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_04.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemBasesNonemptyStatement
import Definitions.hex_f4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDataNonemptyStatement
import Definitions.hex_87.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDeRhamFlagStatement
import Definitions.hex_e3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAt
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_94.hex_54.Thm_GlobalTheory_ModelSum_rank_eq
import Theorems.hex_a2.hex_2c.Thm_GlobalTheory_T_exists_de_rham_flag
import Theorems.hex_d2.hex_af.Thm_GlobalTheory_T_local_system_bases_nonempty
import Theorems.hex_15.hex_49.Thm_GlobalTheory_T_point_data_nonempty
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory GlobalTheory.LocM
namespace GlobalTheory.LocM
theorem _root_.solution (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (p : ℕ) (hp : p.Prime)
    (W : ValuationSubring ℂ) (hW : (p : ℂ) ∈ W.nonunits) : ∃ ct : At S κ p, ct.W = W := by
  have h1 : 1 ≤ S.Dw.p + S.Dw.q := by
    have h₁ := S.rank_eq
    have h₂ := S.two_le
    omega
  obtain ⟨B⟩ := GlobalTheory.T.local_system_bases_nonempty _ A.H S.Dw S.Xo p W hp hW (S.sys.Y p W hp hW) ⟨κ.l, κ.c, κ.good p hp⟩ h1
  have hYY : ∃ Z', IsDRFlag (B.X none) Z' := by
    have h := GlobalTheory.T.exists_de_rham_flag _ A.H S.Dw S.Xo p W hp hW (S.sys.Y p W hp hW) ⟨κ.l, κ.c, κ.good p hp⟩
    have hty : ∀ σ, (B.X none).ty σ = ∅ := B.ty none
    have hiso : IsIso (B.X none).π := B.iso none
    first
      | exact h (B.X none)
      | exact h (B.X none) hty
      | exact h (B.X none) hiso hty
      | exact h (B.X none) hty hiso
      | exact h (B.X none) (fun σ => by rw [hty σ]; exact Finset.empty_subset _)
      | exact h (B.X none) (fun σ k hk => by rw [hty σ] at hk; exact absurd hk (Finset.notMem_empty k))
      | exact h B
  obtain ⟨YY, hYY⟩ := hYY
  have hcl := (S.sys.clauses p W hp hW).2
  exact ⟨⟨hp, W, hW, B, YY, hYY, fun Z y =>
    GlobalTheory.T.point_data_nonempty _ A.H S.Dw S.Xo p W hp hW (S.sys.Y p W hp hW) ⟨κ.l, κ.c, κ.good p hp⟩
      (fun i => ⟨(hcl i).1, (hcl i).2.1⟩) Z.i y.C y.P⟩, rfl⟩
end GlobalTheory.LocM
