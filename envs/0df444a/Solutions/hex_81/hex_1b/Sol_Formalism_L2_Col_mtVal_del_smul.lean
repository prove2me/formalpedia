-- Prove2me | solution 1 for Formalism.L2.Col.mtVal_del_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:38:04.500193+00:00
-- url     : https://prove2.me/submissions/5073f1e5-c888-4ef2-b4c2-88c5f2744204

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Theorems.hex_a9.hex_6d.Thm_Formalism_L2_Col_Deco_N_act
import Theorems.hex_87.hex_fc.Thm_Formalism_L2_Col_roundPk_del

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
namespace Formalism.L2.Col
theorem _root_.solution (j : ℕ) {SG : Finset (HeightOneSpectrum (𝓞 X.E))}
    (a : UF X.E R.nV × GLG X.E R.nV SG) (d : DecoSet X.E R.nV ∅ SG) :
    (mtVal W j SG).Del (a • d) = ((mtVal W j SG).Del d).map (((mtVal W j SG).rho a.1).restrictScalars (𝓞 X.K)) :=
  roundPk_del X _ _ (d.1.N_act a.1.1 a.2)
end Formalism.L2.Col
