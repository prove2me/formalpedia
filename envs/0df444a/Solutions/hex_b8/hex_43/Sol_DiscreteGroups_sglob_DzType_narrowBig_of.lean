-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.narrowBig_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:28:08.741257+00:00
-- url     : https://prove2.me/submissions/c25c0ea9-7a16-4543-9a68-a18f81020e4f

import Mathlib
import Definitions.hex_fe.hex_b6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTypeCut
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Theorems.hex_b4.hex_03.Thm_DiscreteGroups_sglob_DzType_pow_card_units
import Theorems.hex_f5.hex_a0.Thm_DiscreteGroups_sglob_DzType_prod_shift
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (H1 : LCusp) (H2 : LDepth) (H3 : LTame) (H4 : LMatchBig) : NarrowBig := by
  intro E E' Ω _ _ _ _ _ _ _ _ _ _ _ _ g _ A w h w' h' rc hrc i hi n hn hbig hg hN a' ha' K _ _ red hr hk θ hθ τ hτ hf σ hs
    t x z hxz hv
  obtain ⟨a, ha, ε, hε, hL⟩ := hrc
  have hrc' : IsRec h rc := ⟨a, ha, ε, hε, hL⟩
  have hc : IsIrrWD (rc (cls σ)) := (hL.cusp _).1 (H1 E w g i hi n hn τ hτ σ hs)
  have ht : IsTameWD (rc (cls σ)) := (hL.depth _).1 (H2 E w g i hi n τ σ hs)
  have hd : (rc (cls σ)).lpDim = n := hL.dim _
  obtain ⟨ξ, hξ, hξf⟩ := H3 E E' Ω g A w h w' h' i hi n hn hg hN a' ha' K red hr hk (rc (cls σ)) hc ht hd
  obtain ⟨k, hk'⟩ := H4 E E' Ω g A w h w' h' rc hrc' i hi n hn hbig hg hN a' ha' K red hr hk θ hθ τ hτ hf σ hs ξ hξ hξf
  rw [hξf t x z hxz hv]
  have hpos : 0 < g ^ n := pow_pos (Fact.out : g.Prime).pos n
  have hz := pow_card_units w' g n hN K red hr hk hpos z
  have e1 : ∀ j, ((ξ (z ^ g ^ j) : ℂˣ) : ℂ) = ((θ (z ^ g ^ (j + k)) : ℂˣ) : ℂ) := fun j => by
    rw [hk', ← pow_mul, ← pow_add]
  simp_rw [e1]
  refine prod_shift (fun j => ((θ (z ^ g ^ j) : ℂˣ) : ℂ)) n (fun j => ?_) k
  show ((θ (z ^ g ^ (j + n)) : ℂˣ) : ℂ) = ((θ (z ^ g ^ j) : ℂˣ) : ℂ)
  rw [pow_add, mul_comm, pow_mul, hz]
end DiscreteGroups.sglob.DzType
