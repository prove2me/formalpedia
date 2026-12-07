-- Prove2me | solution 2 for Formalism.L2.SG.Pf.ProdEP2Cut.unimod_of_over
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:23:40.188544+00:00
-- url     : https://prove2.me/submissions/c5050f3f-ce5d-46bb-a086-3db5b341b2cf

import Mathlib
import Definitions.hex_82.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ConjSecondFactor
import Definitions.hex_0f.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjOfUnimod
import Theorems.hex_c1.hex_d6.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_unimodAt_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.StabShape Formalism.L2.SG.Pf.ProdE
  Formalism.L2.SG.Pf.ProdEP2Core Formalism.L2.SG.Pf.IndexCocycleOrbits
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Cut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word) {p : PlF D}
theorem _root_.solution (w : Point D.host.E (D.R.rS + 1)) (h : OverAt M δ u u' (p := p) w) : UnimodAt M δ u u' (p := p) w := by
  first
  | exact (Formalism.L2.SG.Pf.ProdEP2Uni.unimodAt_holds w)
  | (intros; exact (Formalism.L2.SG.Pf.ProdEP2Uni.unimodAt_holds w))
  | (apply Formalism.L2.SG.Pf.ProdEP2Uni.unimodAt_holds <;> first | assumption | infer_instance)
