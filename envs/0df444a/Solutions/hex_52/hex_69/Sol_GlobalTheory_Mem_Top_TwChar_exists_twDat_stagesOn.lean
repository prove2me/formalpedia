-- Prove2me | solution 1 for GlobalTheory.Mem.Top.TwChar.exists_twDat_stagesOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:19:58.765168+00:00
-- url     : https://prove2.me/submissions/52b80288-d6fc-4f59-8dd7-20a881b55ae3

import Mathlib
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmbientBaseHeq
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
import Definitions.hex_e3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIs
import Definitions.hex_74.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPlaceIndexMemFirstPairOfCompatibleChoice
import Definitions.hex_6e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIsW
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_f2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationPowSubPowLt
import Definitions.hex_0e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemSqOfRamificationIdx
import Theorems.hex_bf.hex_5f.Thm_GlobalTheory_Mem_Top_TwChar_pickChar_spec
import Theorems.hex_7f.hex_9b.Thm_GlobalTheory_Mem_Top_TwChar_pick_not_over
import Theorems.hex_9f.hex_5e.Thm_GlobalTheory_Mem_Top_TwChar_set_pull
import Theorems.hex_74.hex_f6.Thm_GlobalTheory_Mem_Top_TwChar_exists_enl_roots
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_50.hex_ca.Thm_GlobalTheory_absNorm_prime_iff_inertiaDeg_eq_one_and_finite_ramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.GalToHecke
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.TwChar
attribute [local instance 10000] torsionFree_field
namespace GlobalTheory.Mem.Top.TwChar
theorem _root_.solution (X : Stages) (f : Fr X.B.toPre) (pl : Finset ℕ) (Wt : Set X.B.places.Pl)
    (hsub : ∀ w ∈ Wt, X.B.places.resChar w ∈ pl) (hc : ∀ w, X.B.places.conj w ∈ Wt ↔ w ∈ Wt)
    (s : X.B.places.Pl → X.toD7.ntw.Tw)
    (hl : ∀ w, X.toD7.ntw.l (s w) = X.B.places.resChar w)
    (hs : ∀ w ∈ Wt, s (X.B.places.conj w) = s w)
    (art : Ideles X.toD7.host.E →* Gab X.toD7.host.E X.toD7.nd.Om) (ha : IsGlobalArtin art)
    (A Q : X.toD7.ntw.Tw → Finset (PlE X.toD7.host)) (k : X.toD7.ntw.Tw → ℕ)
    (ψ : ∀ i, X.toD7.ntw.RCG i (Q i) →* (X.toD7.ntw.Ok i (k i))ˣ) (ι : ∀ i, RootIso X.toD7 i (k i)) (Av : ℕ → Finset ℕ)
    (hA : ∀ i (p : ℕ), p ∈ offSet X.B.toPre ∨ p ∈ Av (X.toD7.ntw.l i) → p.Prime → placesOver X.toD7.host.E p ⊆ ↑(A i))
    (hψ : ∀ w ∈ Wt, BlochKatoReduction.Gen.PsiOk (s w) (A (s w)) (Q (s w)) (k (s w)) (ψ (s w))) :
    (∀ i, BlochKatoReduction.Gen.PsiOk i (A i) (Q i) (k i) (ψ i) →
      ReadsPick art i (Q i) (k i) (ψ i) (ι i) (settingChar ha A Q k ψ ι i) ∧
      FrobPick i (Q i) (k i) (ψ i) (ι i) (settingChar ha A Q k ψ ι i) ∧
      IsPsi (H := X.toD7.host) (X.toD7.ntw.l i) (Q i) (settingChar ha A Q k ψ ι i) ∧
      (settingChar ha A Q k ψ ι i).OrderDvd (X.toD7.ntw.l i ^ k i) ∧
      Chr.IsTwist X.toD7.host (offSet X.B.toPre) (settingChar ha A Q k ψ ι i)) ∧
    ∃ T₁ : TwDat X.B, T₁.pl = pl ∧ T₁.Avoids Av ∧
      (∀ w ∈ Wt, T₁.psi w = settingChar ha A Q k ψ ι (s w) ∧ T₁.Q w = Q (s w) ∧ T₁.k w = k (s w)) ∧
      (∀ w, w ∉ Wt → T₁.psi w = 1 ∧ T₁.Q w = ∅ ∧ T₁.k w = 0) ∧
      ∀ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) → ∃ (B' : Base) (h : Enl X.B B'), (∀ z ∈ S, ∃ x : B'.LL, B'.embLL x = z) ∧
        (∀ (w : B'.places.Pl) (z : ℂ), z ^ B'.places.resChar w ^ (pull h T₁).k w = 1 → ∃ x : B'.LL, B'.embLL x = z) ∧
        HEq ((pull h T₁).set (tr h.1 Fr f)) (T₁.set f) := by
  classical
  have h1 : ∀ i, BlochKatoReduction.Gen.PsiOk i (A i) (Q i) (k i) (ψ i) →
      ReadsPick art i (Q i) (k i) (ψ i) (ι i) (settingChar ha A Q k ψ ι i) ∧
      FrobPick i (Q i) (k i) (ψ i) (ι i) (settingChar ha A Q k ψ ι i) ∧
      IsPsi (H := X.toD7.host) (X.toD7.ntw.l i) (Q i) (settingChar ha A Q k ψ ι i) ∧
      (settingChar ha A Q k ψ ι i).OrderDvd (X.toD7.ntw.l i ^ k i) ∧
      Chr.IsTwist X.toD7.host (offSet X.B.toPre) (settingChar ha A Q k ψ ι i) := fun i hi => by
    rw [settingChar, dif_pos hi]
    exact pickChar_spec ha hi (ι i) fun p hp => hA i p (Or.inl hp)
  have h2 : ∀ w ∈ Wt,
      TwProp X.B.toPre (X.B.places.resChar w) (k (s w)) (Q (s w)) (settingChar ha A Q k ψ ι (s w)) := fun w hw => by
    obtain ⟨-, -, a, b, c⟩ := h1 _ (hψ w hw)
    rw [← hl w]
    exact ⟨a, b, c, fun v hv => (pick_not_over (hψ w hw) hv).1⟩
  refine ⟨h1, ofFamilyOn X.B pl Wt hsub hc s Q k (settingChar ha A Q k ψ ι) h2 hs, rfl, fun w v hv hm => ?_,
    fun w hw => ⟨if_pos hw, if_pos hw, if_pos hw⟩, fun w hw => ⟨if_neg hw, if_neg hw, if_neg hw⟩, fun S hS => ?_⟩
  · by_cases hw : w ∈ Wt
    · have hv' : v ∈ Q (s w) :=
        (if_pos hw : (ofFamilyOn X.B pl Wt hsub hc s Q k (settingChar ha A Q k ψ ι) h2 hs).Q w = _) ▸ hv
      have hp := ((GlobalTheory.absNorm_prime_iff_inertiaDeg_eq_one_and_finite_ramified X.toD7.host.E).1 v).2 ((hψ w hw).1 v hv').2.1
      exact (pick_not_over (hψ w hw) hv').2 (hA (s w) _ (Or.inr (hl w ▸ hm)) hp (Ideal.absNorm_mem _))
    · exact Finset.notMem_empty v
        ((if_neg hw : (ofFamilyOn X.B pl Wt hsub hc s Q k (settingChar ha A Q k ψ ι) h2 hs).Q w = _) ▸ hv)
  · obtain ⟨B', h, a, b⟩ := exists_enl_roots (ofFamilyOn X.B pl Wt hsub hc s Q k (settingChar ha A Q k ψ ι) h2 hs) S hS
    exact ⟨B', h, a, fun w z hz => b (plUnder h w) z (by rwa [resChar_plUnder]), set_pull h _ f⟩
end GlobalTheory.Mem.Top.TwChar
