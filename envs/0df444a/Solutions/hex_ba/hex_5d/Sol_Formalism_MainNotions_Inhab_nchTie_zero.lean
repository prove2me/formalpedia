-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.nchTie_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:44:52.658264+00:00
-- url     : https://prove2.me/submissions/ec26a930-4951-4749-9193-97c8500ed089

import Definitions.hex_c7.hex_ee.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraKer
import Definitions.hex_42.hex_a8.Def_Formalism_SharpRestriction_InertJacobiLevels_ResCharConj
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
import Definitions.hex_02.hex_7b.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraEnt
import Theorems.hex_3e.hex_ee.Thm_Formalism_MainNotions_Inhab_nchEmbOf_frac
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.G NumberField IsDedekindDomain
set_option synthInstance.maxHeartbeats 400000
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (D : D7) [∀ μ j, Subsingleton (D.what₂.MtL μ j)]
    [∀ i j b k Q ψ, Subsingleton (D.nexp.MtV i j b k Q ψ)] [IsEmpty D.nd.Loc]
    (hLL0 : ∀ x : D.what₂.LL, x ∈ D.LL0) (hc : NTw.TwCover D.ntw) :
    NChTie D (nchZero D (nchEmbOf D hLL0 hc)) where
  twOf_eq := fun a => isEmptyElim a
  twSide_eq := fun a => isEmptyElim a
  Q_eq := fun a => isEmptyElim a
  psi_eq := ⟨fun _ => 1, fun _ => rfl, fun w _ =>
    (map_one ((nchEmbOf D hLL0 hc).embW w)).trans
      (map_one (algebraMap (D.ntw.Ok ((nchEmbOf D hLL0 hc).twI w) 1)
        (FractionRing (D.ntw.Ok ((nchEmbOf D hLL0 hc).twI w) 1)))).symm, fun a => isEmptyElim a⟩
  embedding_baseField_condition := fun w x y z _ h => nchEmbOf_frac D hLL0 hc w x y z h
end Formalism.MainNotions.Inhab
