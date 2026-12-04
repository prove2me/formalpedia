-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage.passage_from_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:23:17.205152+00:00
-- url     : https://prove2.me/submissions/bd5b41e0-d83d-4351-9005-07fa1115a1fc

import Definitions.hex_71.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassage
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
import Definitions.hex_b2.hex_dd.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MapScale
import Definitions.hex_0c.hex_80.Def_Lemmata_GeneralBFactThirdAlt_Imports
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Theorems.hex_fc.hex_8c.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_LevelAmb_partLat_fg
import Theorems.hex_b9.hex_40.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_LevelAmb_levelFacts
import Theorems.hex_51.hex_71.Thm_Formalism_BranchingDeterminantCap_levelCompare_statement
import Theorems.hex_ce.hex_d7.Thm_Formalism_BranchingDeterminantCap_passageLat_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.L2.Indef
namespace Formalism.L2.GlobalTheoryTheory.DivPassage
theorem _root_.solution : PassageFromLevels := by
  intro K _ _ _ _ Bs Df0 Df1 N S0 S1 A hFr hLat hE0 hE1 hS0 hS1 hSz hRk hD0 hD1 hMx hMu hRows
  obtain ⟨h0p, h0G, h1p, h1G, hla⟩ := hSz
  obtain ⟨hne0, hne1⟩ := hRows
  obtain ⟨hI0, hmu0, hmax0, hdual0⟩ :=
    A.levelFacts A.ι0 A.ep0 A.h0 S0.XE S0.RR hFr hLat hE0 hS0 h0p hne0
  obtain ⟨hI1, hmu1, hmax1, hdual1⟩ :=
    A.levelFacts A.ι1 A.ep1 A.h1 S1.XE S1.RR hFr hLat hE1 hS1 h1p hne1
  have hfg0 : A.latticeAtBaseLevel.FG := A.partLat_fg hLat A.ep0
  have hfg1 : A.latticeAtSharpLevel.FG := A.partLat_fg hLat A.ep1

  have hG1 : (1 : ℝ) ≤ (A.G : ℝ) := by exact_mod_cast le_trans h0p h0G
  have hlogG : 0 ≤ Real.log A.G := Real.log_nonneg hG1
  have hlog0 : Real.log A.h0 ≤ Real.log A.G :=
    Real.log_le_log (by exact_mod_cast h0p) (by exact_mod_cast h0G)
  have hlog1 : Real.log A.h1 ≤ Real.log A.G :=
    Real.log_le_log (by exact_mod_cast h1p) (by exact_mod_cast h1G)

  have hLC0 := Formalism.BranchingDeterminantCap.levelCompare_statement K (Fin A.Dg → K) (Fin A.Dg) (Pi.basisFun K (Fin A.Dg)) A.Xg hFr
    A.latticeAtBaseLevel (A.img A.ι0 S0.RR) A.h0 hfg0 hI0 h0p hS0.1 hS0.2
  have hLC1 := Formalism.BranchingDeterminantCap.levelCompare_statement K (Fin A.Dg → K) (Fin A.Dg) (Pi.basisFun K (Fin A.Dg)) A.Xg hFr
    A.latticeAtSharpLevel (A.img A.ι1 S1.RR) A.h1 hfg1 hI1 h1p hS1.1 hS1.2
  unfold Passage
  intro hde0 hde3 HH0 hHH
  have hmaxRR0 : S0.muMaxRR = Formalism.HN.muMaxDef (Pi.basisFun K (Fin A.Dg))
      (Formalism.BranchingDeterminantCap.scaleFrame (Real.sqrt A.h0) A.Xg) (A.img A.ι0 S0.RR) := hmax0
  have hmaxRR1 : S1.muMaxRR = Formalism.HN.muMaxDef (Pi.basisFun K (Fin A.Dg))
      (Formalism.BranchingDeterminantCap.scaleFrame (Real.sqrt A.h1) A.Xg) (A.img A.ι1 S1.RR) := hmax1
  have hcc0 : S0.muCC = - Formalism.HN.muDef (Pi.basisFun K (Fin A.Dg))
      (Formalism.BranchingDeterminantCap.scaleFrame (Real.sqrt A.h0) A.Xg) (A.img A.ι0 S0.RR) := by
    show Formalism.HN.muDef _ _ _ = _
    rw [hdual0, hmu0]
  have hcc1 : S1.muCC = - Formalism.HN.muDef (Pi.basisFun K (Fin A.Dg))
      (Formalism.BranchingDeterminantCap.scaleFrame (Real.sqrt A.h1) A.Xg) (A.img A.ι1 S1.RR) := by
    show Formalism.HN.muDef _ _ _ = _
    rw [hdual1, hmu1]
  constructor
  ·
    have a1 := (abs_le.mp hLC1.2).2
    have a0 := (abs_le.mp hLC0.2).1
    unfold LevelAmb.MaxT at hMx
    unfold LevelAmb.latticeAtBaseLevel LevelAmb.latticeAtSharpLevel at *
    rw [hmaxRR1]
    rw [hmaxRR0] at hHH
    nlinarith
  ·
    have hRs : ∀ s, A.Rs s ≤ A.latticeAtBaseLevel := by
      intro s y hy
      refine ⟨hy.1, ?_⟩
      obtain ⟨x, hx⟩ := hy.2
      refine ⟨A.es s *ᵥ x, ?_⟩
      show A.ep0 *ᵥ (A.es s *ᵥ x) = y
      rw [Matrix.mulVec_mulVec]; exact hx
    obtain ⟨hr0, hr1⟩ := hRk
    have hr0' : (Formalism.HN.rkK A.latticeAtBaseLevel : ℝ) = ∑ s, (Formalism.HN.rkK (A.Rs s) : ℝ) := by rw [hr0]; push_cast; rfl
    have hr1' : (Formalism.HN.rkK A.latticeAtSharpLevel : ℝ) = ∑ s, (A.nS s : ℝ) * (Formalism.HN.rkK (A.Rs s) : ℝ) := by
      rw [hr1]; push_cast; rfl
    have hP := Formalism.BranchingDeterminantCap.passageLat_of Formalism.BranchingDeterminantCap.levelCompare_statement K (Fin A.Dg → K) (Fin A.Dg)
      (Pi.basisFun K (Fin A.Dg)) A.Xg hFr A.S A.Rs A.nS A.latticeAtBaseLevel A.latticeAtSharpLevel (A.img A.ι0 S0.RR) (A.img A.ι1 S1.RR)
      A.G A.h0 A.h1 A.nbar N.de HH0 hfg0 hfg1 hI0 hI1 h0p h0G h1p h1G hS0.1 hS0.2 hS1.1 hS1.2 hRs hr0' hr1'
      hD1 hD0 hMu.1 hde0 hde3 hMu.2 (hmaxRR0 ▸ hHH)
    rw [hcc0, hcc1]
    have hb : 3 * N.de * (4 * Real.log A.G) ≤ 3 * N.de * (28 * N.la) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith
    nlinarith
end Formalism.L2.GlobalTheoryTheory.DivPassage
