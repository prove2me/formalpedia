-- Prove2me | solution 1 for Besicovitch.gramCertificates_valid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:15:00.166678+00:00
-- url     : https://prove2.me/submissions/5cc13c0b-7a0a-4c31-aa4a-73b99d437f6f

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace Besicovitch
theorem _root_.solution (i : Fin 30) : (gramCertificates i).Valid := by
  fin_cases i <;>
    norm_num [gramCertificates, GramCertificate.Valid, GramCertificate.upperBound,
      dualRadialBound, balance₀, balance₁, balance₂, balance₃, balance₄,
      diagonal₀, diagonal₁, diagonal₂, diagonal₃, diagonal₄, factorGram, factorRow,
      Matrix.vecMulVec, residual, targetOffDiagonal, positivePart, negativePart,
      redFirstLower, blueFirstLower, tenThousandthFactor, barC, gramLambda, gramMu,
      gramFirstPenalty, gramSecondPenalty, weightedFirstPenalty, weightedSecondPenalty,
      weightedConstantTerm, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons]
end Besicovitch
