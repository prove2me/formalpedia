-- Prove2me | solution 3 for QEC.Semantics.FiniteKrausFamily.correctedBy_iff_correctable_toQuantumChannel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:45:38.381675+00:00
-- url     : https://prove2.me/submissions/df0e2d3c-30ba-4161-9dca-fec6185e3625

import Definitions.hex_dc.hex_b1.Def_QEC_Semantics_Channels_Core
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
set_option autoImplicit false
universe u v
open QEC
open QEC.Semantics
open scoped BigOperators
noncomputable section
open QEC.Semantics.FiniteKrausFamily
variable {ι : Type v} [Fintype ι]
variable {H K : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
variable [NormedAddCommGroup K] [InnerProductSpace Complex K] [FiniteQuantumSystem K]
theorem solution
    (E : FiniteKrausFamily ι H K) (hE : E.Complete)
    (C : QuantumCode H) (recovery : QuantumChannel K H) :
    E.CorrectedBy C recovery ↔ Correctable H K C (E.toQuantumChannel hE) recovery := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold E.CorrectedBy; try unfold recovery; try unfold Correctable; first | tauto | simp_all | grind | aesop)
