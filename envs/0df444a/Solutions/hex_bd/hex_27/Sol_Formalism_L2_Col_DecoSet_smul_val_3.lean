-- Prove2me | solution 3 for Formalism.L2.Col.DecoSet.smul_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:43.189356+00:00
-- url     : https://prove2.me/submissions/f4c2f98e-8f40-4e3b-9f4f-08f9c0bc4321

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_da.hex_fe.Def_Formalism_HermitianLattices_DualOrthSum
import Definitions.hex_9b.hex_a4.Def_Formalism_HermitianLattices_NeighbourConstruct
import Definitions.hex_c4.hex_72.Def_Formalism_SatakeDualWeyl_StatementB
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
theorem solution (a : UF E n × GLG E n SG) (d : DecoSet E n ST SG) :
    (a • d).1 = d.1.act a.1.1 a.2 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold act; first | rfl | simp_all | ring | omega | grind | aesop)
