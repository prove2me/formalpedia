-- Prove2me | solution 1 for GlobalTheory.GalCentral.conj_smul_sub_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:33:17.817829+00:00
-- url     : https://prove2.me/submissions/f67abde3-531e-4b62-8eeb-635cd7d5ece1

import Mathlib
import Definitions.hex_d0.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrAtEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_29.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormNonvanishing
import Definitions.hex_3e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoprimeScalarCentralElement
import Theorems.hex_f3.hex_e3.Thm_GlobalTheory_GalCentral_map_int_one
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature GlobalTheory.GalLift GlobalTheory.GalOne
open GlobalTheory GlobalTheory.GalCentral
namespace GlobalTheory.GalCentral
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} (S : Subring R) (β : GL (Fin n) R) {y : GL (Fin n) S}
    {s : Matrix (Fin n) (Fin n) S} {b : S} {M : ℕ} {m : ℤ} (h : b • (y.1 - m • (1 : Matrix (Fin n) (Fin n) S)) = M • s) :
    (b : R) • ((β * Formalism.UG.bc S.subtype y * β⁻¹).1 - m • (1 : Matrix (Fin n) (Fin n) R)) =
      M • (β.1 * s.map S.subtype * (β⁻¹).1) := by
  have e : (b : R) • ((Formalism.UG.bc S.subtype y).1 - m • (1 : Matrix (Fin n) (Fin n) R)) = M • s.map S.subtype := by
    ext i j
    have : S.subtype ((b • (y.1 - m • (1 : Matrix (Fin n) (Fin n) S))) i j) = S.subtype ((M • s) i j) := by rw [h]
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_mul, map_sub, map_int_one, map_nsmul] at this
    exact this
  have e2 : m • (1 : Matrix (Fin n) (Fin n) R) = β.1 * (m • (1 : Matrix (Fin n) (Fin n) R)) * (β⁻¹).1 := by
    rw [mul_smul_comm, mul_one, smul_mul_assoc, Units.mul_inv]
  rw [Units.val_mul, Units.val_mul, e2, ← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm, e, mul_smul_comm, smul_mul_assoc]
end GlobalTheory.GalCentral
