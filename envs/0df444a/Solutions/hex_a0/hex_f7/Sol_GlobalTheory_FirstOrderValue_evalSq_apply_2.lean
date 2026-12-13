-- Prove2me | solution 2 for GlobalTheory.FirstOrderValue.evalSq_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:59:19.195484+00:00
-- url     : https://prove2.me/submissions/6dc6554a-9caa-49c0-83ef-ab2f52b3da34

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_18.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SndSectionValueTranslateProdFirstOrderLinear
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompProdOfFn
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LogKS Formalism.L2.Pj
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FirstOrderValue
theorem solution {S : Type} [CommRing S] (e : S) (he : e * e = 0) (z : DualNumber S) :
    evalSq e he z = z.fst + e * z.snd := by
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
  | (try unfold evalSq; try unfold z.fst; try unfold z.snd; first | rfl | simp_all | ring | omega | grind | aesop)
