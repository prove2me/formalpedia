-- Prove2me | solution 1 for GlobalTheory.ColFilt.bijective_total_of_terms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:39:32.445598+00:00
-- url     : https://prove2.me/submissions/c37d7573-9e18-455a-bf79-98a52db93467

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Theorems.hex_19.hex_bf.Thm_GlobalTheory_ColFilt_restr_v
import Theorems.hex_6d.hex_43.Thm_GlobalTheory_ColFilt_bijective_of_columns
import Theorems.hex_0e.hex_d2.Thm_GlobalTheory_ColFilt_isColumns_total
import Theorems.hex_6e.hex_3f.Thm_P2M_GlobalTheory_ColFilt__Term_zero_ec43401aa586
import Theorems.hex_d9.hex_89.Thm_P2M_GlobalTheory_ColFilt_eq_zero_of__Term_556617533bba
import Theorems.hex_46.hex_bb.Thm_GlobalTheory_ColFilt_isColumns_terms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.ColFilt
open GlobalTheory.EtC
namespace GlobalTheory.ColFilt
theorem _root_.solution : ∀ (R : Type) [CommRing R] (D : HomologicalComplex₂ (Shv R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [D.HasTotal (ComplexShape.up ℤ)], (∀ p k, 0 < p ∨ 0 < k → IsZero ((D.X p).X k)) →
    ∀ (L : Cx R) [L.IsStrictlyLE 0] {J : Type} [Finite J] (Ij : J → Cx R) [∀ j, (Ij j).IsStrictlyGE 0]
      (I : Cx R) [I.IsStrictlyGE 0] (e : J → ℤ)
      (Φ : ∀ n, (∀ j, Cochain L (Ij j) (n - e j)) →+ Cochain (D.total (ComplexShape.up ℤ)) I n),
    (∀ n m, n + 1 = m → ∀ α, Φ m (fun j => δ (n - e j) (m - e j) (α j)) = δ n m (Φ n α)) →
    (∀ (p n : ℤ) (α : ∀ j, Cochain L (Ij j) (n - e j)), (∀ j c q hq, p < c → (α j).v c q hq = 0) →
      ∀ (c k t : ℤ) (h : c + k = t) q hq, p < c → D.ιTotal (ComplexShape.up ℤ) c k t h ≫ (Φ n α).v t q hq = 0) →
    (∀ p ≤ (0 : ℤ), ∃ ψ : ∀ m, (∀ j, CohomologyClass (sgl (L.X p)) (Ij j) (m - e j)) → CohomologyClass (D.X p) I m,
      (∀ m, Function.Bijective (ψ m)) ∧
      ∀ n m, n + p = m → ∀ α : ∀ j, Cochain L (Ij j) (n - e j), (∀ j c q hq, p < c → (α j).v c q hq = 0) →
        ∀ (a : ∀ j, Cocycle (sgl (L.X p)) (Ij j) (m - e j)) (b : Cocycle (D.X p) I m),
          (∀ j q hq hq', sglι (L.X p) ≫ (a j).1.v 0 q hq = (α j).v p q hq') →
          (∀ (k t : ℤ) (h : p + k = t) q hq hq',
            b.1.v k q hq = D.ιTotal (ComplexShape.up ℤ) p k t h ≫ (Φ n α).v t q hq') →
          ψ m (fun j => CohomologyClass.mk (a j)) = CohomologyClass.mk b) →
    ∀ (n : ℤ) (φ : (∀ j, CohomologyClass L (Ij j) (n - e j)) → CohomologyClass (D.total (ComplexShape.up ℤ)) I n),
      (∀ (a : ∀ j, Cocycle L (Ij j) (n - e j)) (b : Cocycle (D.total (ComplexShape.up ℤ)) I n),
        b.1 = Φ n (fun j => (a j).1) → φ (fun j => CohomologyClass.mk (a j)) = CohomologyClass.mk b) →
      Function.Bijective φ := by
  intro R _ D _ hD L _ J _ Ij _ I _ e Φ hd hF hG n φ hφ
  have hv : ∀ (p n : ℤ) (K : Cx R) (α : Cochain L K n), α ∈ van (ιTerm L) K p n → ∀ c q hq, p < c → α.v c q hq = 0 := by
    intro p n K α hα c q hq hc
    have := hα c 0 c (add_zero c) q hq hc
    exact eq_zero_of_ιTerm this
  refine bijective_of_columns (isColumns_terms L) (isColumns_total D hD) Ij I e Φ hd
    (fun p n α hα => hF p n α fun j => hv p _ _ _ (hα j)) (fun p hp => ?_) n φ hφ
  obtain ⟨ψ, hb, hψ⟩ := hG p hp
  refine ⟨ψ, hb, fun n m h α hα a b ha hb => hψ n m h α (fun j => hv p _ _ _ (hα j)) a b
    (fun j q hq hq' => ?_) (fun k t ht q hq hq' => ?_)⟩
  · rw [ha j, restr_v _ _ p _ _ _ _ 0 p q (add_zero p) hq hq', ιTerm_zero]
    exact Iso.inv_hom_id_assoc _ _
  · rw [hb, restr_v _ _ p _ _ _ _ k t q ht hq hq']
end GlobalTheory.ColFilt
