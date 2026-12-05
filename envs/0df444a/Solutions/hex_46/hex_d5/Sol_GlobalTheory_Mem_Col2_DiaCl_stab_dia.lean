-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.DiaCl.stab_dia
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:16:00.705854+00:00
-- url     : https://prove2.me/submissions/48fdd4ad-b969-4098-8d8d-73d13f5f7cab

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondActionOnHermitianChartClasses
import Theorems.hex_c6.hex_12.Thm_GlobalTheory_Mem_Col2_DiaCl_dia_inj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DiaCl
variable {E K : Type} [Field E] [NumberField E] [Field K] {n : ℕ} {S : GStep E K n}
  {ST : Finset (HeightOneSpectrum (𝓞 E))} {A : TDat S ST} {T : ℕ}
theorem solution (h : A.Ok T) (b : S.β) (P : ST) (a : (Res P.1)ˣ) (d : S.D b) :
    MulAction.stabilizer (S.G b) (A.dia b P a d) = MulAction.stabilizer (S.G b) d := by
  ext g
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← h.dia_act]
  exact (dia_inj h b P a).eq_iff
