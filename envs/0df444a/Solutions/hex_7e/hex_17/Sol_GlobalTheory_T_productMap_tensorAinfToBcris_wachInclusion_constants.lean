-- Prove2me | solution 1 for GlobalTheory.T.productMap_tensorAinfToBcris_wachInclusion_constants
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:33:58.807267+00:00
-- url     : https://prove2.me/submissions/a5739f59-965f-4791-bfd0-0595f4f094af

import Mathlib
import Definitions.hex_9d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProductMapTensorAinfToBcrisWachInclusionConstant
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_32.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProductMapTensorAinfToBcrisWachInclusionConstantStatement
import Theorems.hex_89.hex_9b.Thm_GlobalTheory_EvalIdem_component_algebraMap
import Theorems.hex_f3.hex_cc.Thm_GlobalTheory_EvalIdem_component_teich
import Theorems.hex_17.hex_71.Thm_GlobalTheory_EvalIdem_const_eq
import Theorems.hex_91.hex_39.Thm_GlobalTheory_MemLoc_exists_isTiltOf
import Theorems.hex_8d.hex_7b.Thm_GlobalTheory_UnramIdem_aeval_surjective
import Theorems.hex_c8.hex_eb.Thm_GlobalTheory_UnramIdem_exists_hom_level
import Theorems.hex_41.hex_c2.Thm_GlobalTheory_UnramIdem_exists_order
import Theorems.hex_a2.hex_bb.Thm_GlobalTheory_UnramIdem_hom_ext
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL Polynomial
open scoped Formalism.Per
namespace GlobalTheory.UnramIdem
variable {l : ℕ} [Fact l.Prime]
theorem exists_prod_hom : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ emb : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1), Function.Bijective emb → ∃ u : (ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL)) →ₐ[↥(OL LL)] RA LL, (∀ (c : ↥(K0 K)) (m : ℕ), 0 < m → ¬ l ∣ m → (c : Om l) ^ m = 1 → ∀ xb : OCb l, IsTiltOf (c : Om l) m xb → ∀ o : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL), (∀ i, ((o i : ↥(OL LL)) : ↥LL.1) = emb i c) → u o = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] WittVector.teichmuller l xb) ∧ ∀ (S : Type) [CommRing S] [Algebra ↥(OL LL) S] (f f' : (ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL)) →ₐ[↥(OL LL)] S), (∀ (c : ↥(K0 K)) (m : ℕ), 0 < m → ¬ l ∣ m → (c : Om l) ^ m = 1 → ∀ o : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL), (∀ i, ((o i : ↥(OL LL)) : ↥LL.1) = emb i c) → f o = f' o) → f = f' := by
  intro l _ P K s LL _ emb hemb
  have : FiniteDimensional ℚ_[l] ↥(K0 K) := (P.PD K).finK₀
  have : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨Module.finrank_pos.ne'⟩
  have hcard : Module.finrank ℚ_[l] ↥(K0 K) ≤ Fintype.card (ZMod (Module.finrank ℚ_[l] ↥(K0 K))) :=
    (ZMod.card _).ge
  obtain ⟨M, hM, hlM, hsep⟩ := exists_order emb hemb.1
  have gen := exists_hom_level emb hcard hsep
  obtain ⟨c₀, x₀, o₀, u₀, hc₀, hx₀, ho₀, hun, hu₀⟩ := gen M hM hlM dvd_rfl
  refine ⟨u₀, fun c m hm hl hc xb hxb o ho => ?_, fun S _ _ f f' h => ?_⟩
  · obtain ⟨-, -, -, u, -, -, -, -, hu⟩ := gen (M * m) (Nat.mul_pos hM hm)
      (fun h => ((Fact.out : l.Prime).dvd_mul.1 h).elim hlM hl) (dvd_mul_right _ _)
    have e1 := hu₀ c₀ M dvd_rfl hc₀ x₀ hx₀ o₀ ho₀
    have e2 := hu c₀ M (dvd_mul_right _ _) hc₀ x₀ hx₀ o₀ ho₀
    have e3 : u₀ o = u o := by
      obtain ⟨p, rfl⟩ := aeval_surjective hun o
      have e4 := e1.trans e2.symm
      exact (aeval_algHom_apply u₀ o₀ p).symm.trans
        ((congrArg (fun t : RA LL => aeval t p) e4).trans (aeval_algHom_apply u o₀ p))
    have hc' : c ^ m = 1 := by exact_mod_cast hc
    exact e3.trans (hu c m (dvd_mul_left _ _) hc' xb hxb o ho)
  · exact hom_ext hun f f' (h c₀ M hM hlM (congrArg Subtype.val hc₀) o₀ ho₀)
end GlobalTheory.UnramIdem
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.unramifiedIntegers_tensor_eq_letterwise_product_Ainf : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ emb : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1), Function.Bijective emb → ∃ u : (ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL)) →ₐ[↥(OL LL)] RA LL, (∀ (c : ↥(K0 K)) (m : ℕ), 0 < m → ¬ l ∣ m → (c : Om l) ^ m = 1 → ∀ xb : OCb l, IsTiltOf (c : Om l) m xb → ∀ o : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL), (∀ i, ((o i : ↥(OL LL)) : ↥LL.1) = emb i c) → u o = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] WittVector.teichmuller l xb) ∧ ∀ (S : Type) [CommRing S] [Algebra ↥(OL LL) S] (f f' : (ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL)) →ₐ[↥(OL LL)] S), (∀ (c : ↥(K0 K)) (m : ℕ), 0 < m → ¬ l ∣ m → (c : Om l) ^ m = 1 → ∀ o : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL), (∀ i, ((o i : ↥(OL LL)) : ↥LL.1) = emb i c) → f o = f' o) → f = f' := by
  first | exact @GlobalTheory.UnramIdem.exists_prod_hom | exact GlobalTheory.UnramIdem.exists_prod_hom | (intros; apply GlobalTheory.UnramIdem.exists_prod_hom <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.EvalIdem
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {LL : FinExt l}
set_option maxHeartbeats 800000
theorem component_const : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I → ∀ β : RA LL →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B, IsBeta AI β → ∀ (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR), (∀ c : ↥(K0 K), ι (Γ.emb i c) = algebraMap ↥(K0 K) P.R.BdR c) → ∀ o : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL), Algebra.TensorProduct.productMap ι P.ιB (β (I.io (fun j => PowerSeries.C (o j)))) = ι (o i : ↥LL.1) := by
  intro l _ P AI T K s LL hG Γ R I hI β hβ i ι hι o
  obtain ⟨-, -, hu⟩ := GlobalTheory.T.unramifiedIntegers_tensor_eq_letterwise_product_Ainf l P K s LL hG Γ.emb Γ.emb_bij
  refine const_eq
    (fun a => ∃ (c : ↥(K0 K)) (m : ℕ), 0 < m ∧ ¬ l ∣ m ∧ (c : Om l) ^ m = 1 ∧
      ∀ j, ((a j : ↥(OL LL)) : ↥LL.1) = Γ.emb j c)
    (fun S _ _ f f' h => hu S f f' fun c m hm hl hc a ha => h a ⟨c, m, hm, hl, hc, ha⟩) I.io
    ((Algebra.TensorProduct.productMap ι P.ιB).toRingHom.comp β)
    (ι.toRingHom.comp (algebraMap ↥(OL LL) ↥LL.1)) i (component_algebraMap hβ ι) ?_ o
  rintro a ⟨c, m, hm, hl, hc, ha⟩
  obtain ⟨xb, hxb⟩ := GlobalTheory.MemLoc.exists_isTiltOf (c : Om l) m hm hl hc
  have h1 := component_teich hβ ι c m hm hl hc xb hxb
  rw [← hI c m hm hl hc xb hxb a ha, ← hι, ← ha] at h1
  exact h1
end GlobalTheory.EvalIdem
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
set_option maxHeartbeats 1000000
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I → ∀ β : RA LL →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B, IsBeta AI β → ∀ (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR), (∀ c : ↥(K0 K), ι (Γ.emb i c) = algebraMap ↥(K0 K) P.R.BdR c) → ∀ o : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL), Algebra.TensorProduct.productMap ι P.ιB (β (I.io (fun j => PowerSeries.C (o j)))) = ι (o i : ↥LL.1) := by
  first | exact @GlobalTheory.EvalIdem.component_const | exact GlobalTheory.EvalIdem.component_const | (intros; apply GlobalTheory.EvalIdem.component_const <;> assumption)
