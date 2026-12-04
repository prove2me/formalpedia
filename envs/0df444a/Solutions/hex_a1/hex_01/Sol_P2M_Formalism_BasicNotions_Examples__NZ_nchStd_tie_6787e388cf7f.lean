-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_nchStd_tie_6787e388cf7f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:04:04.871493+00:00
-- url     : https://prove2.me/submissions/20130989-89ca-45e7-884a-8f6979916326

import Definitions.hex_a9.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldMul
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
import Definitions.hex_e5.hex_47.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EACentral
import Theorems.hex_2d.hex_3b.Thm_P2M_Formalism_BasicNotions_Examples__NZ_nchN_tie_a13d9db149fc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.Inhab
open scoped TensorProduct
variable (D : D7) [hL : IsEmpty D.nd.Loc] (C : TwCore D.R D.host D.what₂ D.LL0 D.nd) (Ed : NzE C) (n : ℕ → ℕ)
  (he : ∀ g : G0g D.nd, D.what₂.embLL ((Ed.eL g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
variable (Z : StdRows D n)
variable (hLL0 : ∀ x : D.what₂.LL, x ∈ D.LL0)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : NChTie (recN D C (Ed.toIn n) he) (nchStd D C Ed n he Z hLL0) :=
  nchN_tie D C (Ed.toIn n) he _ _
end Formalism.BasicNotions.Examples₂.NZ
