-- Prove2me | solution 1 for GlobalTheory.ConjAvg.conjAvg_gen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:02:43.106315+00:00
-- url     : https://prove2.me/submissions/8487321c-1b5b-4c46-a3f2-0527b25fbedd

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpMemFixed
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_38.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfNotFinite
import Theorems.hex_75.hex_29.Thm_GlobalTheory_ConjAvg_avg_eq_of_le
import Theorems.hex_e9.hex_37.Thm_GlobalTheory_ConjAvg_isHecke_conj
import Theorems.hex_1e.hex_7e.Thm_GlobalTheory_ConjAvg_isHecke_smul
import Theorems.hex_bc.hex_2f.Thm_GlobalTheory_ConjAvg_isHecke_sum
import Theorems.hex_0b.hex_41.Thm_GlobalTheory_ConjAvg_isHecke_zero
import Theorems.hex_de.hex_ad.Thm_GlobalTheory_ConjAvg_twTr_conj
import Theorems.hex_11.hex_95.Thm_GlobalTheory_TwTrLevel_out_eq_of_inv
import Theorems.hex_d8.hex_16.Thm_GlobalTheory_TwTrLin_twTr_linear
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ConjAvg
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (K : Subgroup G) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (ρ : Representation ℂ G V) (K' : Subgroup G) (hK'o : IsOpen (K' : Set G)) (hle : K' ≤ K)
    (hn : (K'.subgroupOf K).Normal) (f : G → ℂ) (hf : IsHecke K' f) :
    IsHecke K' (fun g => avg fun k : K => f ((k : G)⁻¹ * g * k)) ∧
    (∀ k ∈ K, ∀ g, (fun g => avg fun k : K => f ((k : G)⁻¹ * g * k)) (k⁻¹ * g * k) =
      (fun g => avg fun k : K => f ((k : G)⁻¹ * g * k)) g) ∧
    (∀ g, avg (fun k : K => (fun g => avg fun k : K => f ((k : G)⁻¹ * g * k)) ((k : G)⁻¹ * g * k)) =
      (fun g => avg fun k : K => f ((k : G)⁻¹ * g * k)) g) ∧
    twTr ρ K K' (fun g => avg fun k : K => f ((k : G)⁻¹ * g * k)) LinearMap.id = twTr ρ K K' f LinearMap.id := by
  set F : G → ℂ := fun g => avg fun k : K => f ((k : G)⁻¹ * g * k) with hFdef
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  set N := K'.subgroupOf K with hNdef
  haveI : Finite (K ⧸ N) := Subgroup.quotient_finite_of_isOpen _ (hK'o.preimage continuous_subtype_val)
  haveI : Fintype (K ⧸ N) := Fintype.ofFinite _
  have hu : ∀ g, ∀ x : K, ∀ n ∈ N, f (((x * n : K) : G)⁻¹ * g * (x * n : K)) = f ((x : G)⁻¹ * g * x) := by
    intro g x n hn
    have hn' : (n : G) ∈ K' := Subgroup.mem_subgroupOf.mp hn
    have e : ((x * n : K) : G)⁻¹ * g * (x * n : K) = (n : G)⁻¹ * ((x : G)⁻¹ * g * x) * n := by
      simp only [Subgroup.coe_mul]; group
    rw [e, (hf.2 _ hn' _).2, (hf.2 _ (K'.inv_mem hn') _).1]
  have havg : ∀ g, F g = (N.index : ℂ)⁻¹ * ∑ j : K ⧸ N, f (((j.out : K) : G)⁻¹ * g * (j.out : K)) := by
    intro g
    rw [hFdef]
    dsimp only
    rw [avg_eq_of_le N _ (hu g), finsum_eq_sum_of_fintype]
  have hidx : (N.index : ℂ) = (Fintype.card (K ⧸ N) : ℂ) := by
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  have hne : (Fintype.card (K ⧸ N) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := K ⧸ N)).ne'
  let φ : K ⧸ N → G → ℂ := fun j g => f (((j.out : K) : G)⁻¹ * g * (j.out : K))
  have hFφ : F = (N.index : ℂ)⁻¹ • ∑ j, φ j := by
    funext g
    rw [havg]
    simp only [φ, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hφ : ∀ j, IsHecke K' (φ j) := fun j => isHecke_conj hle hn (j.out).2 hf
  have hFH : IsHecke K' F := by
    rw [hFφ]
    exact isHecke_smul _ (isHecke_sum _ _ hφ)
  have hinv : ∀ k ∈ K, ∀ g, F (k⁻¹ * g * k) = F g := by
    intro k hk g
    rw [havg, havg]
    congr 1
    let k₀ : K := ⟨k, hk⟩
    set u : K → ℂ := fun x => f ((x : G)⁻¹ * g * x) with hu_def
    have h1 : ∀ j : K ⧸ N, f (((j.out : K) : G)⁻¹ * (k⁻¹ * g * k) * (j.out : K)) = u (k₀ • j).out := by
      intro j
      have e1 : (k₀ • j : K ⧸ N) = QuotientGroup.mk (k₀ * j.out) := by
        conv_lhs => rw [← QuotientGroup.out_eq' j]
        rfl
      rw [e1, GlobalTheory.TwTrLevel.out_eq_of_inv N u (fun x n hn => hu g x n hn)]
      simp only [hu_def, Subgroup.coe_mul, k₀, _root_.mul_inv_rev, mul_assoc]
    simp_rw [h1]
    exact Equiv.sum_comp (MulAction.toPerm k₀) (fun j : K ⧸ N => u j.out)
  have hconst : ∀ g, avg (fun k : K => F ((k : G)⁻¹ * g * k)) = F g := by
    intro g
    have e : (fun k : K => F ((k : G)⁻¹ * g * k)) = fun _ => F g := funext fun k => hinv k k.2 g
    rw [e, avg_eq_of_le N _ (fun _ _ _ => rfl), finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← mul_assoc, hidx, inv_mul_cancel₀ hne, one_mul]
  have lin := GlobalTheory.TwTrLin.twTr_linear G K hKo hKc V ρ (MonoidHom.id G) (fun _ => rfl) LinearMap.id
    (fun _ => rfl) K' ⟨hK'o, hle, fun k hk => hk⟩
  have hsum : ∀ s : Finset (K ⧸ N),
      twTr ρ K K' (∑ j ∈ s, φ j) LinearMap.id = ∑ j ∈ s, twTr ρ K K' (φ j) LinearMap.id := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 := (lin.1 0 0 0 (isHecke_zero K') (isHecke_zero K')).2.1
      simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, (lin.1 _ _ 0 (hφ a) (isHecke_sum s φ hφ)).1, ih]
  have hconj : ∀ j, twTr ρ K K' (φ j) LinearMap.id = twTr ρ K K' f LinearMap.id :=
    fun j => twTr_conj ρ hK'o hle hn (j.out).2 hf
  refine ⟨hFH, hinv, hconst, ?_⟩
  rw [hFφ, (lin.1 _ 0 _ (isHecke_sum _ _ hφ) (isHecke_zero K')).2.1, hsum]
  simp only [hconj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, hidx, inv_mul_cancel₀ hne, one_mul]
