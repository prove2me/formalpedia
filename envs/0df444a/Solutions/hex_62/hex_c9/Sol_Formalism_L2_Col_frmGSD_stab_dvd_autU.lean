-- Prove2me | solution 1 for Formalism.L2.Col.frmGSD_stab_dvd_autU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:00:38.944823+00:00
-- url     : https://prove2.me/submissions/5a86a6ef-a3fa-4ab8-b7cb-217cd3bad259

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Theorems.hex_7d.hex_33.Thm_Formalism_L2_Col_dga_frm_stab_inj
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.HermitianLatticesTheory
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {X : Fields} {R : Ranks} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace Formalism.L2.Col
theorem _root_.solution (C : CoefPk X n (DecoF X.E n ST SG Q)) (Λ : LevFam X.E X.K n SG) (Θ : LevQFam X.E X.K n Q)
    (p : DecoF X.E n ST SG Q) :
    Nat.card (MulAction.stabilizer (frmGSD C Λ Θ).G p) ∣ Nat.card (autU X.E n p.deco.lat) := by
  let φ : MulAction.stabilizer (frmGSD C Λ Θ).G p →* autU X.E n p.deco.lat :=
    ((MonoidHom.fst (UF X.E n) (↥Λ.grp × ↥Θ.grp)).comp (MulAction.stabilizer (frmGSD C Λ Θ).G p).subtype).codRestrict _ fun a => by
      rw [MulAction.mem_stabilizer_iff]
      exact Subtype.ext (congrArg (fun q : DecoF X.E n ST SG Q => q.1.1.1.N) a.2)
  refine Subgroup.card_dvd_of_injective φ fun a b hab => ?_
  have h1 : (a.1.1 : UF X.E n) = b.1.1 := congrArg Subtype.val hab
  exact Subtype.ext (dga_frm_stab_inj Λ Θ p a.2 b.2 h1)
end Formalism.L2.Col
