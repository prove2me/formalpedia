-- Prove2me | solution 1 for Formalism.L2.Col.quadFields_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:02:02.64216+00:00
-- url     : https://prove2.me/submissions/d27b2515-527d-4b2a-85c7-9c97ca528a9a

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Theorems.hex_23.hex_b4.Thm_Formalism_L2_Col_finrank_KQ
import Theorems.hex_e4.hex_27.Thm_Formalism_L2_Col_quad_conjE
import Theorems.hex_2c.hex_b7.Thm_Formalism_L2_Col_quad_emb_star
import Theorems.hex_e5.hex_1d.Thm_Formalism_L2_Col_quad_emb_ne
import Theorems.hex_a2.hex_d8.Thm_Formalism_L2_Col_quad_emb_all
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_f6.hex_9f.Thm_Formalism_L2_DIV_sig0Conj
import Theorems.hex_90.hex_9f.Thm_Formalism_L2_DIV_totComplex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable (d : ℕ) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ d ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution (hd : 0 < d) : (quadFields d ι LL hE).Ok where
  realF := inferInstanceAs (IsTotallyReal ℚ)
  rankE := finrank_KQ hd
  star_F := fun x => (congrArg (cLL ι (KQ d)) (eq_ratCast (algebraMap ℚ (KQ d)) x)).trans
    ((map_ratCast (cLL ι (KQ d)) x).trans (eq_ratCast (algebraMap ℚ (KQ d)) x).symm)
  conjE := quad_conjE d ι
  cplxE := totComplex ι (KQ d) d hd le_rfl
  emb_star := fun _ x => quad_emb_star d ι LL hE x
  card_Tau := (Module.finrank_self ℚ).symm
  emb_inj := fun _ _ _ => rfl
  emb_ne := fun _ _ h => quad_emb_ne d ι LL hE hd fun x => RingHom.congr_fun h x
  emb_all := fun φ => ⟨(), (quad_emb_all d ι LL hE hd φ).imp (fun h => RingHom.ext h) (fun h => RingHom.ext h)⟩
  cplxK := totComplex ι LL d hd hE
  normalK := ‹Normal ℚ LL›
  conjK := ⟨sig0 ι LL, sig0Conj ι LL⟩
  quad := by
    have htop : ∀ x : (quadFields d ι LL hE).E, x ∈ (quadFields d ι LL hE).Kq := fun x _ _ => rfl
    let f : (quadFields d ι LL hE).Kq →ₗ[ℚ] KQ d := (RingHom.toRatAlgHom (quadFields d ι LL hE).Kq.subtype).toLinearMap
    have hf : Function.Bijective f := ⟨Subtype.val_injective, fun x => ⟨⟨x, htop x⟩, rfl⟩⟩
    exact (LinearEquiv.ofBijective f hf).finrank_eq.trans (finrank_KQ hd)
end Formalism.L2.Col
