-- Prove2me | solution 1 for CoupledLayerProduct.coupled_layer_tensor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T08:18:27.761366+00:00
-- url     : https://prove2.me/submissions/dd66a23d-bd50-40fc-9502-f497029a6171

import Mathlib
import Definitions.hex_bd.hex_90.Def_CoupledLayerProduct_Basic
import Definitions.hex_6d.hex_54.Def_CoupledLayerProduct_Tensor

open CoupledLayerProduct

private abbrev F := ZMod 2

private def xlin (Ω : Type*) : (Ω → F) →ₗ[F] Pauli Ω where
  toFun := Xop
  map_add' := by intros; simp [Xop]
  map_smul' := by intros; simp [Xop]

private def zlin (Ω : Type*) : (Ω → F) →ₗ[F] Pauli Ω where
  toFun := Zop
  map_add' := by intros; simp [Zop]
  map_smul' := by intros; simp [Zop]

private theorem xsum {Ω ι : Type*} [Fintype ι] (c : ι → F) (v : ι → Ω → F) :
    Xop (∑ i, c i • v i) = ∑ i, c i • Xop (v i) := by
  change xlin Ω _ = ∑ i, c i • xlin Ω (v i)
  simp [map_sum]

private theorem zsum {Ω ι : Type*} [Fintype ι] (c : ι → F) (v : ι → Ω → F) :
    Zop (∑ i, c i • v i) = ∑ i, c i • Zop (v i) := by
  change zlin Ω _ = ∑ i, c i • zlin Ω (v i)
  simp [map_sum]

private theorem symp_sum {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (c : ι → F) (v : ι → Pauli Ω) (m : Pauli Ω) :
    symp (∑ i, c i • v i) m = ∑ i, c i * symp (v i) m := by
  let f : Pauli Ω →ₗ[F] F :=
    ⟨⟨fun p => symp p m, fun p q => symp_add_left p q m⟩,
      fun a p => symp_smul_left a p m⟩
  change f _ = ∑ i, c i * f (v i)
  simp [map_sum, smul_eq_mul]

private theorem symp_sum' {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (v : ι → Pauli Ω) (m : Pauli Ω) :
    symp (∑ i, v i) m = ∑ i, symp (v i) m := by
  simpa using symp_sum (fun _ => 1) v m

private theorem xz_single {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (i : Ω) (v : Ω → F) : symp (Xop (Pi.single i 1)) (Zop v) = v i := by
  simp [symp, Xop, Zop, Pi.single_apply, ite_mul]

private theorem zx_single {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (i : Ω) (v : Ω → F) : symp (Zop (Pi.single i 1)) (Xop v) = v i := by
  simp [symp, Xop, Zop, Pi.single_apply, ite_mul]

private theorem xx {Ω : Type*} [Fintype Ω] (u v : Ω → F) :
    symp (Xop u) (Xop v) = 0 := by simp [symp, Xop]

private theorem zz {Ω : Type*} [Fintype Ω] (u v : Ω → F) :
    symp (Zop u) (Zop v) = 0 := by simp [symp, Zop]

private theorem add_self_F (x : F) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem span_family_mem {M ι : Type*} [AddCommGroup M] [Module F M]
    (f : ι → M) (i : ι) : f i ∈ Submodule.span F (Set.range f) :=
  Submodule.subset_span ⟨i, rfl⟩

private theorem span_blocks {M A B : Type*} [AddCommGroup M] [Module F M]
    [Fintype A] [Fintype B] (g : A → B → M) {x : M}
    (hx : x ∈ Submodule.span F (Set.range fun p : A × B => g p.1 p.2)) :
    ∃ c : B → A → F, (∑ b, ∑ a, c b a • g a b) = x := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
  refine ⟨fun b a => c (a, b), ?_⟩
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact hc

section

variable {A1 Q1 B1 A2 Q2 B2 : Type*}
    [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
    [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
    [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
    (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2)

private theorem pair_xi_beta (a : A1) (r : Q2) (q : Q1) (b : B2) :
    symp (xi C1 C2 a r) (beta C1 C2 q b) = 0 := by
  simp [xi, layerX, beta, symp_add_left, xsum, symp_sum, eAB, eQQ, xz_single,
    Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite,
    ite_mul, ite_and, add_self_F, mul_comm]

private theorem pair_zeta_alpha (b : B1) (r : Q2) (q : Q1) (a : A2) :
    symp (zeta C1 C2 b r) (alpha C1 C2 q a) = 0 := by
  simp [zeta, layerZ, alpha, symp_add_left, zsum, symp_sum, eBA, eQQ, zx_single,
    Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite,
    ite_mul, ite_and, add_self_F, mul_comm]

private theorem pair_mu_beta (c : A1 → F) (d : B2) (q : Q1) (b : B2) :
    symp (mu C1 C2 c d) (beta C1 C2 q b) =
      if d = b then ∑ a, c a * C1.hX a q else 0 := by
  by_cases h : d = b <;>
    simp [mu, beta, xsum, symp_sum, eAB, eQQ, xz_single, Pi.single_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h]

private theorem pair_nu_alpha (c : B1 → F) (d : A2) (q : Q1) (a : A2) :
    symp (nu C1 C2 c d) (alpha C1 C2 q a) =
      if d = a then ∑ b, c b * C1.hZ b q else 0 := by
  by_cases h : d = a <;>
    simp [nu, alpha, zsum, symp_sum, eBA, eQQ, zx_single, Pi.single_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h]

private theorem xi_commutes (a : A1) (r : Q2) :
    ∀ m ∈ couplingSet C1 C2, symp (xi C1 C2 a r) m = 0 := by
  rintro m (⟨⟨q, d⟩, rfl⟩ | ⟨⟨q, b⟩, rfl⟩)
  · simp [xi, layerX, alpha, symp_add_left, xx]
  · exact pair_xi_beta C1 C2 a r q b

private theorem zeta_commutes (b : B1) (r : Q2) :
    ∀ m ∈ couplingSet C1 C2, symp (zeta C1 C2 b r) m = 0 := by
  rintro m (⟨⟨q, a⟩, rfl⟩ | ⟨⟨q, d⟩, rfl⟩)
  · exact pair_zeta_alpha C1 C2 b r q a
  · simp [zeta, layerZ, beta, symp_add_left, zz]

omit [Fintype B1] [Fintype A2] [Fintype B2] in
private theorem mu_inside (c : A1 → F) (b : B2) :
    mu C1 C2 c b ∈ S0 C1 C2 := by
  rw [mu, xsum]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Or.inl (Or.inr ⟨(a, b), rfl⟩) : _ ∈ S0gens C1 C2))

omit [Fintype A1] [Fintype A2] [Fintype B2] in
private theorem nu_inside (c : B1 → F) (a : A2) :
    nu C1 C2 c a ∈ S0 C1 C2 := by
  rw [nu, zsum]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Or.inr ⟨(b, a), rfl⟩ : _ ∈ S0gens C1 C2))

private theorem mu_commutes (c : A1 → F) (b : B2) (hc : IsXMetacheck C1 c) :
    ∀ m ∈ couplingSet C1 C2, symp (mu C1 C2 c b) m = 0 := by
  rintro m (⟨⟨q, a⟩, rfl⟩ | ⟨⟨q, d⟩, rfl⟩)
  · simp [mu, alpha, xx]
  · simp [pair_mu_beta, hc q]

private theorem nu_commutes (c : B1 → F) (a : A2) (hc : IsZMetacheck C1 c) :
    ∀ m ∈ couplingSet C1 C2, symp (nu C1 C2 c a) m = 0 := by
  rintro m (⟨⟨q, d⟩, rfl⟩ | ⟨⟨q, b⟩, rfl⟩)
  · simp [pair_nu_alpha, hc q]
  · simp [nu, beta, zz]

private theorem commutant_factor
    {P : Pauli (Qubits A1 Q1 B1 A2 Q2 B2)}
    (h : P ∈ commutantIn (S0 C1 C2) (couplingSet C1 C2)) :
    P ∈ Submodule.span F
      (Set.range (fun p : A1 × Q2 => xi C1 C2 p.1 p.2) ∪
       Set.range (fun p : B1 × Q2 => zeta C1 C2 p.1 p.2) ∪
       {P | ∃ (r : A1 → F) (b2 : B2), IsXMetacheck C1 r ∧ P = mu C1 C2 r b2} ∪
       {P | ∃ (m : B1 → F) (a2 : A2), IsZMetacheck C1 m ∧ P = nu C1 C2 m a2}) := by
  classical
  let L := Submodule.span F
    (Set.range (fun p : A1 × Q2 => xi C1 C2 p.1 p.2) ∪
     Set.range (fun p : B1 × Q2 => zeta C1 C2 p.1 p.2))
  let Ux := Submodule.span F (Set.range fun p : A1 × B2 =>
    Xop (eAB p.1 p.2 : Qubits A1 Q1 B1 A2 Q2 B2 → F))
  let Uz := Submodule.span F (Set.range fun p : B1 × A2 =>
    Zop (eBA p.1 p.2 : Qubits A1 Q1 B1 A2 Q2 B2 → F))
  have hL : L ≤ commutantIn (⊤ : Submodule F (Pauli (Qubits A1 Q1 B1 A2 Q2 B2)))
      (couplingSet C1 C2) := by
    apply Submodule.span_le.mpr
    rintro _ (⟨⟨a, q⟩, rfl⟩ | ⟨⟨b, q⟩, rfl⟩)
    · exact ⟨Submodule.mem_top, xi_commutes C1 C2 a q⟩
    · exact ⟨Submodule.mem_top, zeta_commutes C1 C2 b q⟩
  have hS : S0 C1 C2 ≤ L ⊔ (Ux ⊔ Uz) := by
    apply Submodule.span_le.mpr
    rintro _ (((⟨⟨a, q⟩, rfl⟩ | ⟨⟨b, q⟩, rfl⟩) | ⟨⟨a, b⟩, rfl⟩) | ⟨⟨b, a⟩, rfl⟩)
    · have hxi : xi C1 C2 a q ∈ L := Submodule.subset_span (Or.inl ⟨(a, q), rfl⟩)
      have hu : Xop (∑ b, C2.hZ b q • eAB a b) ∈ Ux := by
        rw [xsum]
        exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (span_family_mem _ (a, b))
      have hf := Submodule.sub_mem (L ⊔ (Ux ⊔ Uz)) (Submodule.mem_sup_left hxi)
        (Submodule.mem_sup_right (Submodule.mem_sup_left hu))
      change layerX C1 C2 a q ∈ L ⊔ (Ux ⊔ Uz)
      simpa only [xi, add_sub_cancel_right] using hf
    · have hzeta : zeta C1 C2 b q ∈ L := Submodule.subset_span (Or.inr ⟨(b, q), rfl⟩)
      have hu : Zop (∑ a, C2.hX a q • eBA b a) ∈ Uz := by
        rw [zsum]
        exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (span_family_mem _ (b, a))
      have hf := Submodule.sub_mem (L ⊔ (Ux ⊔ Uz)) (Submodule.mem_sup_left hzeta)
        (Submodule.mem_sup_right (Submodule.mem_sup_right hu))
      change layerZ C1 C2 b q ∈ L ⊔ (Ux ⊔ Uz)
      simpa only [zeta, add_sub_cancel_right] using hf
    · exact Submodule.mem_sup_right (Submodule.mem_sup_left (span_family_mem _ (a, b)))
    · exact Submodule.mem_sup_right (Submodule.mem_sup_right (span_family_mem _ (b, a)))
  obtain ⟨l, hl, u, hu, rfl⟩ := Submodule.mem_sup.mp (hS h.1)
  obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨cx, hcx⟩ := span_blocks (fun a b => Xop (eAB a b)) hx
  obtain ⟨cz, hcz⟩ := span_blocks (fun b a => Zop (eBA b a)) hz
  simp_rw [← xsum] at hcx
  simp_rw [← zsum] at hcz
  change (∑ b, mu C1 C2 (cx b) b) = x at hcx
  change (∑ a, nu C1 C2 (cz a) a) = z at hcz
  have comm (m) (hm : m ∈ couplingSet C1 C2) : symp (x + z) m = 0 := by
    have hc := h.2 m hm
    rwa [symp_add_left, (hL hl).2 m hm, zero_add] at hc
  have cxmeta (b : B2) : IsXMetacheck C1 (cx b) := by
    intro q
    have hc := comm (beta C1 C2 q b) (Or.inr ⟨(q, b), rfl⟩)
    rw [← hcx, ← hcz, symp_add_left, symp_sum', symp_sum'] at hc
    simp_rw [pair_mu_beta] at hc
    simpa [nu, beta, zz] using hc
  have czmeta (a : A2) : IsZMetacheck C1 (cz a) := by
    intro q
    have hc := comm (alpha C1 C2 q a) (Or.inl ⟨(q, a), rfl⟩)
    rw [← hcx, ← hcz, symp_add_left, symp_sum', symp_sum'] at hc
    simp_rw [pair_nu_alpha] at hc
    simpa [mu, alpha, xx] using hc
  rw [← hcx, ← hcz]
  apply Submodule.add_mem _
  · exact Submodule.span_mono (fun _ h => Or.inl (Or.inl h)) hl
  apply Submodule.add_mem _
  · exact Submodule.sum_mem _ fun b _ =>
      Submodule.subset_span (Or.inl (Or.inr ⟨cx b, b, cxmeta b, rfl⟩))
  · exact Submodule.sum_mem _ fun a _ =>
      Submodule.subset_span (Or.inr ⟨cz a, a, czmeta a, rfl⟩)

end

theorem solution
    {A1 Q1 B1 A2 Q2 B2 : Type*}
    [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
    [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
    [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
    (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) :
    codeSwitch (S0 C1 C2) (couplingSet C1 C2) =
      Submodule.span (ZMod 2)
        (Set.range (fun p : Q1 × A2 => alpha C1 C2 p.1 p.2) ∪
         Set.range (fun p : Q1 × B2 => beta C1 C2 p.1 p.2) ∪
         Set.range (fun p : A1 × Q2 => xi C1 C2 p.1 p.2) ∪
         Set.range (fun p : B1 × Q2 => zeta C1 C2 p.1 p.2) ∪
         {P | ∃ (r : A1 → ZMod 2) (b2 : B2), IsXMetacheck C1 r ∧ P = mu C1 C2 r b2} ∪
         {P | ∃ (m : B1 → ZMod 2) (a2 : A2), IsZMetacheck C1 m ∧ P = nu C1 C2 m a2}) := by
  apply le_antisymm
  · unfold codeSwitch
    apply sup_le
    · exact Submodule.span_mono (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h))))
    · intro P h
      apply Submodule.span_mono _ (commutant_factor C1 C2 h)
      intro p hp
      simp only [Set.mem_union] at hp ⊢
      tauto
  · apply Submodule.span_le.mpr
    rintro _ (((((ha | hb) | ⟨⟨a, q⟩, rfl⟩) | ⟨⟨b, q⟩, rfl⟩) |
      ⟨c, b, hc, rfl⟩) | ⟨c, a, hc, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inl ha : _ ∈ couplingSet C1 C2))
    · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inr hb : _ ∈ couplingSet C1 C2))
    · apply Submodule.mem_sup_right
      refine ⟨?_, xi_commutes C1 C2 a q⟩
      unfold xi
      have hLayer : layerX C1 C2 a q ∈ S0 C1 C2 :=
        Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨(a, q), rfl⟩)))
      refine (S0 C1 C2).add_mem hLayer ?_
      rw [xsum]
      exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inl (Or.inr ⟨(a, b), rfl⟩) : _ ∈ S0gens C1 C2))
    · apply Submodule.mem_sup_right
      refine ⟨?_, zeta_commutes C1 C2 b q⟩
      unfold zeta
      have hLayer : layerZ C1 C2 b q ∈ S0 C1 C2 :=
        Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨(b, q), rfl⟩)))
      refine (S0 C1 C2).add_mem hLayer ?_
      rw [zsum]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inr ⟨(b, a), rfl⟩ : _ ∈ S0gens C1 C2))
    · exact Submodule.mem_sup_right ⟨mu_inside C1 C2 c b, mu_commutes C1 C2 c b hc⟩
    · exact Submodule.mem_sup_right ⟨nu_inside C1 C2 c a, nu_commutes C1 C2 c a hc⟩
