-- Prove2me | solution 1 for LatticePrepro.QuadraticVerifier.Tables.latticeFamily_hasGap
-- status  : ACCEPTED   (prove)
-- author  : @WizardOfMenlo
-- created : 2026-11-20T00:24:15.44785+00:00
-- url     : https://prove2.me/submissions/59084f9c-15e1-41bb-ae3f-fd751e2ec7ad

import Mathlib
import Definitions.hex_9b.hex_05.Def_LatticePrepro_Basic_Blocks
import Definitions.hex_30.hex_99.Def_LatticePrepro_Reduction_LinearSystem
import Definitions.hex_9f.hex_be.Def_LatticePrepro_Conversions_Codes
import Definitions.hex_44.hex_93.Def_LatticePrepro_Conversions_Codes_Ext
import Definitions.hex_42.hex_39.Def_LatticePrepro_Conversions_ConstructionA
import Definitions.hex_de.hex_23.Def_LatticePrepro_Conversions_ConstructionA_Ext
import Definitions.hex_4d.hex_be.Def_LatticePrepro_Conversions_Hadamard
import Definitions.hex_e4.hex_ee.Def_LatticePrepro_Conversions_Hadamard_Ext
import Definitions.hex_4a.hex_8a.Def_LatticePrepro_Conversions_Padding
import Definitions.hex_d3.hex_b6.Def_LatticePrepro_Conversions_Lattices
import Definitions.hex_b5.hex_65.Def_LatticePrepro_Conversions_Lattices_Ext
import Definitions.hex_94.hex_48.Def_LatticePrepro_Lattices_Distance
import Definitions.hex_a3.hex_33.Def_LatticePrepro_Moments_Basic
import Definitions.hex_7e.hex_88.Def_LatticePrepro_Moments_Representation
import Definitions.hex_d3.hex_36.Def_LatticePrepro_Verifier_Quadratic
import Definitions.hex_ae.hex_f5.Def_LatticePrepro_Reduction_FixedSystem
import Definitions.hex_cc.hex_05.Def_LatticePrepro_Tables_Digits
import Definitions.hex_7c.hex_01.Def_LatticePrepro_Tables_FieldSetup
import Definitions.hex_9e.hex_26.Def_LatticePrepro_Tables_Hankel
import Definitions.hex_a5.hex_e4.Def_LatticePrepro_Tables_Construction
import Definitions.hex_79.hex_a9.Def_LatticePrepro_Tables_ElementTable
import Definitions.hex_1a.hex_fa.Def_LatticePrepro_Tables_TableSoundness
import Definitions.hex_84.hex_c8.Def_LatticePrepro_Tables_Explicit
import Definitions.hex_06.hex_f3.Def_LatticePrepro_Lattices_Mathlib
import Definitions.hex_70.hex_a6.Def_LatticePrepro_Main
import Definitions.hex_ce.hex_11.Def_LatticePrepro_Verifier_Gates
import Definitions.hex_9e.hex_6b.Def_LatticePrepro_Verifier_Circuit
import Definitions.hex_08.hex_ac.Def_LatticePrepro_Verifier_Expr
import Definitions.hex_d4.hex_07.Def_LatticePrepro_Verifier_ThreeSAT
import Definitions.hex_db.hex_e4.Def_LatticePrepro_ThreeSAT
import Definitions.hex_53.hex_6a.Def_LatticePrepro_ThreeSAT_Ext
import Definitions.hex_a9.hex_cb.Def_LatticePrepro_Explicit
import Theorems.hex_56.hex_e8.Thm_LatticePrepro_QuadraticVerifier_Tables_latticeFamily_hasGap_of_eq

namespace LatticePrepro end LatticePrepro
namespace LatticePrepro.QuadraticVerifier end LatticePrepro.QuadraticVerifier
namespace LatticePrepro.QuadraticVerifier.Tables end LatticePrepro.QuadraticVerifier.Tables

namespace LatticePrepro

namespace QuadraticVerifier

variable {p : ℕ} [hp : Fact p.Prime]

namespace Tables

variable {V : QuadraticVerifier p} {δ : ℝ}

/-- **Theorem 5.1 for lattices**, for the lattice of the paper: for every norm exponent
`1 ≤ p ≤ ∞` with `s = min {p, 2}`, every `0 < ε < 1/s`, every quadratic verifier `V` over `𝔽_2`
and every choice of tables `T`, the lattice family `T.latticeFamily pn` has full rank and
dimension `M ≤ (S + 1)^C` with `C = sizeExp 2 (1 - s ε)`, and with the radius
`R = T.latticeRadius pn`, `x ∈ L(V)` implies `dist_p(t_x, Λ) ≤ R` and `x ∉ L(V)` implies
`dist_p(t_x, Λ) > M^{1/s - ε} · R`. -/
private theorem latticeFamily_hasGap (pn : PNorm) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / pn.s)
    {V : QuadraticVerifier 2} (T : V.Tables (1 - pn.s * ε)) :
    (T.latticeFamily pn).HasGap pn (T.latticeRadius pn) ε V.Language (V.S + 1)
      (sizeExp 2 (1 - pn.s * ε)) :=
  latticeFamily_hasGap_of_eq pn rfl hε hε1 T

end Tables

end QuadraticVerifier

end LatticePrepro

open LatticePrepro
open LatticePrepro.QuadraticVerifier
variable {p : ℕ} [hp : Fact p.Prime]
open LatticePrepro.QuadraticVerifier.Tables
variable {V : QuadraticVerifier p} {δ : ℝ}
theorem solution (pn : PNorm) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / pn.s)
    {V : QuadraticVerifier 2} (T : V.Tables (1 - pn.s * ε)) :
    (T.latticeFamily pn).HasGap pn (T.latticeRadius pn) ε V.Language (V.S + 1)
      (sizeExp 2 (1 - pn.s * ε)) :=
  @LatticePrepro.QuadraticVerifier.Tables.latticeFamily_hasGap pn ε hε hε1 V T
