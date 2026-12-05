-- Prove2me | solution 1 for Formalism.L2.KerInert.local_orthonormal_basis
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:31:32.803509+00:00
-- url     : https://prove2.me/submissions/f79c4af2-47d7-4d48-8829-bf6afc979c11

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Theorems.hex_e0.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_conj_conj
import Theorems.hex_1f.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_emb_conj
import Theorems.hex_94.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_sum_tau_trace
import Theorems.hex_50.hex_78.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_card_eq
import Theorems.hex_51.hex_bd.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_mm_unimod
import Theorems.hex_ce.hex_6d.Thm_Formalism_L2_KerInert_FrLocB_Sp_le
import Theorems.hex_8c.hex_fc.Thm_Formalism_L2_KerInert_FrLocB_aa_fg
import Theorems.hex_2b.hex_48.Thm_Formalism_L2_KerInert_FrLocB_cK_int
import Theorems.hex_b7.hex_ce.Thm_Formalism_L2_KerInert_FrLocB_cK_nat
import Theorems.hex_1d.hex_a1.Thm_Formalism_L2_KerInert_FrLocB_hK_of_mem
import Theorems.hex_25.hex_7d.Thm_Formalism_L2_KerInert_FrLocB_hK_smul_left
import Theorems.hex_cf.hex_e1.Thm_Formalism_L2_KerInert_FrLocB_hK_smul_right
import Theorems.hex_00.hex_ac.Thm_Formalism_L2_KerInert_FrLocB_hK_sum_smul_right
import Theorems.hex_42.hex_a6.Thm_Formalism_L2_KerInert_FrLocB_hK_symm
import Theorems.hex_e7.hex_0b.Thm_Formalism_L2_KerInert_FrLocB_intAt_det
import Theorems.hex_f4.hex_5a.Thm_Formalism_L2_KerInert_FrLocB_isInt_cast
import Theorems.hex_44.hex_ef.Thm_Formalism_L2_KerInert_FrLocB_lamC_phi
import Theorems.hex_bc.hex_4b.Thm_Formalism_L2_KerInert_FrLocB_mem_one_by_one_lattice_iff
import Theorems.hex_18.hex_0b.Thm_Formalism_L2_KerInert_FrLocB_nat_mult
import Theorems.hex_42.hex_df.Thm_Formalism_L2_KerInert_FrLocB_nat_of_Sp
import Theorems.hex_0b.hex_b2.Thm_Formalism_L2_KerInert_FrLocB_ne_zero_of_coprime
import Theorems.hex_53.hex_5e.Thm_Formalism_L2_KerInert_FrLocB_norm_le_of_intAt
import Theorems.hex_85.hex_6c.Thm_Formalism_L2_KerInert_FrLocB_okK_smul_mem
import Theorems.hex_d6.hex_7f.Thm_Formalism_L2_KerInert_FrLocB_one_mem_AA
import Theorems.hex_8d.hex_cb.Thm_Formalism_L2_KerInert_FrLocB_uniform_den
import Theorems.hex_f6.hex_09.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_lamC_embT
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.KerInert.FrLocB
open NumberField
section Gen
variable {K : Type*} [Field K] [NumberField K]
attribute [local instance] spanPrime
theorem exists_loc_basis {V : Type*} [AddCommGroup V] [Module K V] (p : ℕ) [hp : Fact p.Prime]
    (A : AddSubgroup V) (hfg : A.FG) (hO : ∀ (c : 𝓞 K) (y : V), y ∈ A → ((c : K)) • y ∈ A) :
    ∃ (n : ℕ) (b : Fin n → V), LinearIndependent K b ∧
      (∀ i, ∃ s : ℕ, Nat.Coprime s p ∧ (s : K) • b i ∈ A) ∧
      ∀ y ∈ A, ∃ s : ℕ, Nat.Coprime s p ∧ ∃ c : Fin n → 𝓞 K, (s : K) • y = ∑ i, ((c i : K)) • b i := by
  classical
  obtain ⟨T, hT⟩ := hfg
  have hS := Sp_le (K := K) p
  let R := Localization.subalgebra.ofField K (Sp K p) hS
  haveI : IsDedekindDomain R := IsLocalization.isDedekindDomain (𝓞 K) hS R
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by simp [hp.out.ne_zero]
  haveI : IsPrincipalIdealRing R :=
    IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (𝓞 K) (Ideal.span {(p : ℤ)}) hp0 (Sₚ := R)
  haveI : IsScalarTower R K V := IsScalarTower.of_algebraMap_smul (fun r v => rfl)
  let M : Submodule R V := Submodule.span R (T : Set V)
  haveI : Module.Finite R M := Module.Finite.span_of_finite R T.finite_toSet
  haveI : Module.IsTorsionFree R V := ⟨fun r hr x y h => by
    have hr0 : (r : K) ≠ 0 := fun h0 => hr.ne_zero (Subtype.ext h0)
    exact smul_right_injective V hr0 h⟩
  haveI : Module.IsTorsionFree R M :=
    Function.Injective.moduleIsTorsionFree M.subtype Subtype.val_injective (fun r m => rfl)
  obtain ⟨n, bas⟩ := Module.basisOfFiniteTypeTorsionFree' (R := R) (M := M)
  have natsmul : ∀ (s : ℕ) (y : V), y ∈ A → (s : K) • y ∈ A := fun s y hy => by
    rw [Nat.cast_smul_eq_nsmul]; exact A.nsmul_mem hy s
  have key : ∀ x ∈ M, ∃ s : ℕ, Nat.Coprime s p ∧ (s : K) • x ∈ A := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, Nat.coprime_one_left p, by rw [Nat.cast_one, one_smul, ← hT]; exact AddSubgroup.subset_closure hy⟩
    | zero => exact ⟨1, Nat.coprime_one_left p, by rw [smul_zero]; exact A.zero_mem⟩
    | add x y _ _ h1 h2 =>
      obtain ⟨s1, hs1, m1⟩ := h1
      obtain ⟨s2, hs2, m2⟩ := h2
      refine ⟨s1 * s2, Nat.Coprime.mul_left hs1 hs2, ?_⟩
      have e : ((s1 * s2 : ℕ) : K) • (x + y) = (s2 : K) • ((s1 : K) • x) + (s1 : K) • ((s2 : K) • y) := by
        rw [smul_add, smul_smul, smul_smul, Nat.cast_mul, mul_comm (s2 : K) (s1 : K)]
      rw [e]
      exact A.add_mem (natsmul _ _ m1) (natsmul _ _ m2)
    | smul r x _ h =>
      obtain ⟨s, hs, m⟩ := h
      obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.surj (Sp K p) r
      obtain ⟨s0, hs0, u, hu⟩ := nat_of_Sp (K := K) t.2
      refine ⟨s0 * s, Nat.Coprime.mul_left hs0 hs, ?_⟩
      have hatK : (r : K) * ((t : 𝓞 K) : K) = ((a : 𝓞 K) : K) := congrArg Subtype.val hat
      have hs0K : ((s0 : ℕ) : K) = ((u : 𝓞 K) : K) * ((t : 𝓞 K) : K) := by
        rw [← map_natCast (algebraMap (𝓞 K) K) s0, hu, map_mul]
      have e : ((s0 * s : ℕ) : K) • (r • x) = (((u * a : 𝓞 K)) : K) • ((s : K) • x) := by
        show ((s0 * s : ℕ) : K) • ((r : K) • x) = _
        rw [smul_smul, smul_smul, Nat.cast_mul, hs0K]
        congr 1
        rw [show (((u * a : 𝓞 K)) : K) = ((u : 𝓞 K) : K) * ((a : 𝓞 K) : K) from rfl, ← hatK]
        ring
      rw [e]
      exact hO _ _ m
  refine ⟨n, fun i => (bas i : V), ?_, fun i => key _ (bas i).2, ?_⟩
  · have h1 : LinearIndependent R (M.subtype ∘ bas) := bas.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
    exact (LinearIndependent.iff_fractionRing (R := R) (K := K)).1 h1
  · intro y hy
    have hyM : y ∈ M := by
      rw [← hT] at hy
      exact (AddSubgroup.closure_le M.toAddSubgroup).2 (fun z hz => Submodule.subset_span hz) hy
    have hsum := congrArg Subtype.val (bas.sum_repr ⟨y, hyM⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
    obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite (Sp K p) (fun i => bas.repr ⟨y, hyM⟩ i)
    choose a ha using ht
    obtain ⟨s0, hs0, u, hu⟩ := nat_of_Sp (K := K) t.2
    refine ⟨s0, hs0, fun i => u * a i, ?_⟩
    have hs0K : ((s0 : ℕ) : K) = ((u : 𝓞 K) : K) * ((t : 𝓞 K) : K) := by
      rw [← map_natCast (algebraMap (𝓞 K) K) s0, hu, map_mul]
    have haK : ∀ i, ((a i : 𝓞 K) : K) = ((t : 𝓞 K) : K) * ((bas.repr ⟨y, hyM⟩ i : R) : K) := by
      intro i
      have := congrArg Subtype.val (ha i)
      exact this
    conv_lhs => rw [← hsum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ((s0 : ℕ) : K) • (((bas.repr ⟨y, hyM⟩ i : R) : K) • (bas i : V)) = _
    rw [smul_smul, hs0K]
    congr 1
    rw [show (((u * a i : 𝓞 K)) : K) = ((u : 𝓞 K) : K) * ((a i : 𝓞 K) : K) from rfl, haK i]
    ring
end Gen
end Formalism.L2.KerInert.FrLocB
end
end
section
noncomputable section
namespace Formalism.L2.KerInert.FrLocB
open NumberField
section Gen
variable {K : Type*} [Field K] [NumberField K]
attribute [local instance] spanPrime
theorem exists_loc_basis_unif {V : Type*} [AddCommGroup V] [Module K V] (p : ℕ) [hp : Fact p.Prime]
    (A : AddSubgroup V) (hfg : A.FG) (hO : ∀ (c : 𝓞 K) (y : V), y ∈ A → ((c : K)) • y ∈ A) :
    ∃ (n : ℕ) (b : Fin n → V), LinearIndependent K b ∧
      (∀ i, ∃ s : ℕ, Nat.Coprime s p ∧ (s : K) • b i ∈ A) ∧
      ∃ S : ℕ, Nat.Coprime S p ∧ ∀ y ∈ A, ∃ c : Fin n → 𝓞 K, (S : K) • y = ∑ i, ((c i : K)) • b i := by
  obtain ⟨n, b, hli, hmem, hsp⟩ := exists_loc_basis p A hfg hO
  obtain ⟨T, hT⟩ := hfg
  obtain ⟨S, hS, hSp⟩ := uniform_den p b T (fun y hy => hsp y (hT ▸ AddSubgroup.subset_closure hy))
  exact ⟨n, b, hli, hmem, S, hS, fun y hy => hSp y (hT ▸ hy)⟩
end Gen
end Formalism.L2.KerInert.FrLocB
end
end
section
noncomputable section
namespace Formalism.L2.KerInert.FrLocB
open NumberField
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
section Lat
variable {D : D7}
theorem exists_basis (D : D7) (p : ℕ) [hp : Fact p.Prime] :
    ∃ b : Fin (Fintype.card D.what₂.Tau) → D.host.E, LinearIndependent D.host.K b ∧
      ⊤ ≤ Submodule.span D.host.K (Set.range b) ∧
      (∀ i, ∃ s : ℕ, Nat.Coprime s p ∧ (s : D.host.K) • b i ∈ AAs D) ∧
      ∃ S : ℕ, Nat.Coprime S p ∧ ∀ y ∈ AAs D, ∃ c : Fin (Fintype.card D.what₂.Tau) → 𝓞 D.host.K,
        (S : D.host.K) • y = ∑ i, ((c i : D.host.K)) • b i := by
  obtain ⟨n, b, hli, hmem, S, hS, hsp⟩ := exists_loc_basis_unif (K := D.host.K) (V := D.host.E) p
    (AAs D).toAddSubgroup (aa_fg D) (fun c y hy => okK_smul_mem c hy)
  have hspan : ⊤ ≤ Submodule.span D.host.K (Set.range b) := by
    intro x _
    obtain ⟨k, hk, hint⟩ := nat_mult (D := D) x
    have hmx : (k : D.host.E) * x ∈ AAs D := by
      have := Submodule.smul_mem (AAs D) (⟨(k : D.host.E) * x, hint⟩ : 𝓞 D.host.E) (one_mem_AA D)
      have e : (⟨(k : D.host.E) * x, hint⟩ : 𝓞 D.host.E) • (1 : D.host.E) = (k : D.host.E) * x := by
        rw [Algebra.smul_def, mul_one]; rfl
      first | simpa [Algebra.smul_def] using this | (convert this using 1; exact e.symm)
    obtain ⟨c, hc⟩ := hsp _ hmx
    have hS0 : ((S : D.host.K) * (k : D.host.K)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast ne_zero_of_coprime p hS) (by exact_mod_cast hk.ne')
    have hx : x = ((S : D.host.K) * (k : D.host.K))⁻¹ • ∑ i, ((c i : D.host.K)) • b i := by
      rw [← hc]
      show x = ((S : D.host.K) * (k : D.host.K))⁻¹ • ((S : D.host.K) • ((k : D.host.E) * x))
      rw [show (k : D.host.E) * x = (k : D.host.K) • x from by
        rw [Algebra.smul_def]; rfl]
      rw [smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hS0, one_smul]
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hn : n = Fintype.card D.what₂.Tau := by
    rw [G0.card_eq D, Module.finrank_eq_card_basis (Module.Basis.mk hli hspan), Fintype.card_fin]
  subst hn
  exact ⟨b, hli, hspan, hmem, S, hS, hsp⟩
end Lat
end Formalism.L2.KerInert.FrLocB
end
end
section
noncomputable section
namespace Formalism.L2.KerInert.FrLocB
open NumberField
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem local_orthonormal_basis : LocBasisMM := by
  classical
  intro D p _ hp5 hin lam
  obtain ⟨b, hli, hspan, hmem, S, hS, hsp⟩ := exists_basis D p
  let bm : Fin (Fintype.card D.what₂.Tau) → Matrix (Fin 1) (Fin 1) D.host.E := fun m => Matrix.of fun _ _ => b m
  let G : Matrix (Fin (Fintype.card D.what₂.Tau)) (Fin (Fintype.card D.what₂.Tau)) D.host.K := Matrix.of fun m k => G0.hK D (b m) (b k)
  have hmemE : ∀ i, ∃ s : ℕ, Nat.Coprime s p ∧ (s : D.host.E) * b i ∈ AAs D := by
    intro i
    obtain ⟨s, hs, h⟩ := hmem i
    exact ⟨s, hs, by simpa [Algebra.smul_def] using h⟩

  have hLoc : LocBasis D p (YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 1) (Formalism.MainNotions.StandardLatticesGL3.stdL D 1)) bm := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congrFun (congrFun hg 0) 0
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, bm, Matrix.of_apply] at h0
      exact Fintype.linearIndependent_iff.1 hli g h0 i
    · intro i
      obtain ⟨s, hs, h⟩ := hmemE i
      refine ⟨s, hs, (mem_one_by_one_lattice_iff _).2 ?_⟩
      simpa [bm] using h
    · intro y hy
      obtain ⟨c, hc⟩ := hsp _ ((mem_one_by_one_lattice_iff y).1 hy)
      refine ⟨S, hS, c, ?_⟩
      refine Matrix.ext fun i j => ?_
      fin_cases i; fin_cases j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, bm, Matrix.of_apply]
      rw [Algebra.smul_def, map_natCast] at hc
      simp only [Algebra.smul_def] at hc
      exact hc

  have hGint : ∀ m k, IntAt p (G m k) := by
    intro m k
    obtain ⟨s, hs, h1⟩ := hmemE m
    obtain ⟨t, ht, h2⟩ := hmemE k
    refine ⟨s * t, Nat.Coprime.mul_left hs ht, ?_⟩
    have := hK_of_mem D h1 h2
    rw [show (s : D.host.E) * b m = (s : D.host.K) • b m from by rw [Algebra.smul_def, map_natCast],
      show (t : D.host.E) * b k = (t : D.host.K) • b k from by rw [Algebra.smul_def, map_natCast],
      hK_smul_left, hK_smul_right, cK_nat] at this
    have e : ((s * t : ℕ) : D.host.K) * G m k = (s : D.host.K) * ((t : D.host.K) * G0.hK D (b m) (b k)) := by
      simp only [G, Matrix.of_apply]; rw [Nat.cast_mul]; ring
    rw [e]; exact isInt_cast this

  let bK : Module.Basis (Fin (Fintype.card D.what₂.Tau)) D.host.K D.host.E := Module.Basis.mk hli hspan
  have hB := traceForm_nondegenerate D.host.K D.host.E
  let z := (Algebra.traceForm D.host.K D.host.E).dualBasis hB bK
  let w : Fin (Fintype.card D.what₂.Tau) → D.host.E := fun n => D.host.conj (z n)
  have hw : ∀ m n, G0.hK D (b m) (w n) = if m = n then 1 else 0 := by
    intro m n
    have h1 := LinearMap.BilinForm.apply_dualBasis_left hB bK n m
    rw [Algebra.traceForm_apply, Module.Basis.mk_apply] at h1
    show Algebra.trace D.host.K D.host.E (b m * D.host.conj (D.host.conj (z n))) = _
    rw [CU.conj_conj, mul_comm, h1]
  have hwS : ∀ n, (S : D.host.K) • w n ∈ AAs D := by
    intro n
    rw [SD.mm_unimod]
    intro y hy
    obtain ⟨c, hc⟩ := hsp y hy
    have e1 : G0.hK D ((S : D.host.K) • w n) y = G0.cK D (c n) := by
      rw [hK_smul_left, ← cK_nat D S]
      have e2 : G0.cK D (S : D.host.K) * G0.hK D (w n) y = G0.hK D (w n) ((S : D.host.K) • y) := by
        rw [hK_smul_right]
      rw [e2, hc, hK_sum_smul_right]
      rw [Finset.sum_eq_single n]
      · rw [hK_symm, hw, if_pos rfl, map_one, mul_one]
      · intro i _ hi
        rw [hK_symm, hw, if_neg hi, map_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ n) h
    show G0.hK D ((S : D.host.K) • w n) y ∈ _
    rw [e1]
    exact ⟨⟨G0.cK D (c n), isInt_cast (cK_int D (isInt_cast (c n).2))⟩, rfl⟩
  choose c' hc' using fun n => hsp _ (hwS n)
  have hSS : ((S : D.host.K) * S) ≠ 0 := by
    have : (S : D.host.K) ≠ 0 := by exact_mod_cast ne_zero_of_coprime p hS
    exact mul_ne_zero this this
  let H : Matrix (Fin (Fintype.card D.what₂.Tau)) (Fin (Fintype.card D.what₂.Tau)) D.host.K := Matrix.of fun n k => ((c' n k : D.host.K)) / ((S : D.host.K) * S)
  have hwH : ∀ n, w n = ∑ k, H n k • b k := by
    intro n
    have e := hc' n
    rw [smul_smul] at e
    calc w n = ((S : D.host.K) * S)⁻¹ • (((S : D.host.K) * S) • w n) := by
          rw [smul_smul, inv_mul_cancel₀ hSS, one_smul]
      _ = ∑ k, H n k • b k := by
          rw [e, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [smul_smul]
          congr 1
          simp only [H, Matrix.of_apply]
          rw [div_eq_inv_mul]
  let Hc : Matrix (Fin (Fintype.card D.what₂.Tau)) (Fin (Fintype.card D.what₂.Tau)) D.host.K := Matrix.of fun k n => G0.cK D (H n k)
  have hGH : G * Hc = 1 := by
    refine Matrix.ext fun m n => ?_
    rw [Matrix.mul_apply, Matrix.one_apply, ← hw m n, hwH n, hK_sum_smul_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [G, Hc, Matrix.of_apply]
    ring
  have hHint : ∀ k n, IntAt p (Hc k n) := by
    intro k n
    refine ⟨S * S, Nat.Coprime.mul_left hS hS, ?_⟩
    have e : ((S * S : ℕ) : D.host.K) * Hc k n = G0.cK D ((c' n k : D.host.K)) := by
      simp only [Hc, H, Matrix.of_apply]
      rw [← cK_nat D (S * S), ← map_mul]
      congr 1
      rw [Nat.cast_mul]
      have hS1 : (S : D.host.K) ≠ 0 := by exact_mod_cast ne_zero_of_coprime p hS
      field_simp
    rw [e]
    exact isInt_cast (cK_int D (isInt_cast (c' n k).2))

  have hdet : G.det * Hc.det = 1 := by rw [← Matrix.det_mul, hGH, Matrix.det_one]
  let ψ : D.host.K →+* ℂ_[p] := lam.comp ((phiQ D).comp (algebraMap D.host.K D.host.E))
  have hn1 : ‖ψ G.det‖ = 1 := by
    have h1 := norm_le_of_intAt p ψ (intAt_det p G hGint)
    have h2 := norm_le_of_intAt p ψ (intAt_det p Hc hHint)
    have h3 : ‖ψ G.det‖ * ‖ψ Hc.det‖ = 1 := by rw [← norm_mul, ← map_mul, hdet, map_one, norm_one]
    nlinarith [norm_nonneg (ψ G.det), norm_nonneg (ψ Hc.det)]
  refine ⟨bm, hLoc, ?_, ?_⟩
  · have e : (Matrix.of fun m n => lamC lam (D.host.φ₀ ((hYY D (bm m) (bm n) : D.host.K) : D.host.E))) =
        ψ.mapMatrix G := by
      ext m n
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, G, ψ, RingHom.comp_apply, lamC_phi]
      congr 3
      unfold hYY G0.hK
      simp [bm]
    rw [e, ← RingHom.map_det]
    exact hn1
  ·
    let e := Fintype.equivFin D.what₂.Tau
    let N : Matrix D.what₂.Tau D.what₂.Tau ℂ := Matrix.of fun τ τ' => embT D τ (b (e τ'))
    have hGN : (D.host.φ₀.comp (algebraMap D.host.K D.host.E)).mapMatrix (G.submatrix e e) =
        N.transpose * N.map (starRingEnd ℂ) := by
      ext τ₁ τ₂
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, RingHom.comp_apply,
        Matrix.mul_apply, Matrix.transpose_apply, N, G, Matrix.of_apply]
      show D.host.φ₀ ((Algebra.trace D.host.K D.host.E (b (e τ₁) * D.host.conj (b (e τ₂))) : D.host.K) : D.host.E) = _
      rw [← FL.sum_tau_trace]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, CU.emb_conj]
    have hGne : G.det ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
    have hNne : N.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hGN
      rw [← RingHom.map_det, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul] at h1
      exact hGne ((map_eq_zero_iff _ (D.host.φ₀.comp (algebraMap D.host.K D.host.E)).injective).1 h1)
    let NQ : Matrix D.what₂.Tau D.what₂.Tau Qbar := Matrix.of fun τ τ' => IntegralOrthonormalChange.embQ D τ (b (e τ'))
    have hNQ : (algebraMap Qbar ℂ).mapMatrix NQ = N := by
      ext τ τ'; rfl
    have hNQne : NQ.det ≠ 0 := by
      intro h0
      apply hNne
      rw [← hNQ, ← RingHom.map_det, h0, map_zero]
    have e2 : (Matrix.of fun (τ τ' : D.what₂.Tau) =>
        lamC lam (embT D τ (bm (Fintype.equivFin D.what₂.Tau τ') 0 0))) = lam.mapMatrix NQ := by
      ext τ τ'
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, bm, NQ]
      exact IntegralOrthonormalChange.lamC_embT D lam τ _
    rw [e2, ← RingHom.map_det]
    exact (map_ne_zero lam).2 hNQne
end Formalism.L2.KerInert.FrLocB
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
theorem solution : LocBasisMM := by
  exact FrLocB.local_orthonormal_basis
