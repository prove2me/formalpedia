-- Prove2me | solution 1 for GlobalTheory.ShFam.Mumford.mumfordU_shimOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:11:24.32612+00:00
-- url     : https://prove2.me/submissions/3b5a6880-4648-46e1-b6f1-ce701a02b516

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_70.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeFormula
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
import Theorems.hex_2b.hex_e1.Thm_GlobalTheory_ShFam_Mumford_src

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.ShFam
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Mumford
namespace GlobalTheory.ShFam.Mumford
theorem _root_.solution : GlobalTheory.Published.MumfordProportionality → ∀ (D : D7) (A : Amb D) (F : SrcFam A) (L : CmList A)
    (C : CxSt D.what₂.LL) (K : CutSt C) (R : ResSt C) (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ))
    (ng : NgPkg) (k : Kits F L C jC ng) (w : Dat D (Lv A)), MumfordU (shimOf K R k w) :=
  fun h _ _ F L _ _ _ _ _ k w c la => src h (F.at w) L (k.at w).Φ c la
end GlobalTheory.ShFam.Mumford
