-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.kunnethAlgebra_field
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:16:24.585726+00:00
-- url     : https://prove2.me/submissions/cbe2f99d-1e5f-4a7a-b0ee-7080a8b1981c

import Definitions.hex_1f.hex_34.Def_HodgeComputerFormal_CechDeRham_KunnethAlgebraField
import Theorems.hex_42.hex_83.Thm_HodgeComputer_Formal_CechDeRham_kunnethAlgebra_homotopy

set_option autoImplicit false

noncomputable section

open TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

section FieldKunnethProof

variable {K : Type u} [Field K]

def H_equiv_of_d_eq_zero (C : KComplex.{u, v} K) (hd : ∀ n, C.d n = 0) (n : ℤ) :
    C.H n ≃ₗ[K] C.obj n := by
  have hcyc : C.cycles n = ⊤ := by
    rw [KComplex.cycles, hd n, LinearMap.ker_zero]
  have hbd : C.boundariesInCycles n = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [Submodule.mem_bot]
    apply Subtype.ext
    change x = 0
    have hd0 : C.dEq (sub_add_cancel n 1) y = 0 := by
      have haux : ∀ (i j : ℤ) (hij : i + 1 = j) (v : C.obj i), C.dEq hij v = 0 := by
        intro i j hij v; subst hij; change C.d i v = 0; rw [hd i]; rfl
      exact haux (n - 1) n (sub_add_cancel n 1) y
    exact hy.symm.trans hd0
  exact (Submodule.quotEquivOfEqBot (C.boundariesInCycles n) hbd).trans
    (LinearEquiv.ofBijective (C.cycles n).subtype
      ⟨Submodule.injective_subtype _, fun x => ⟨⟨x, by rw [hcyc]; trivial⟩, rfl⟩⟩)

/-- Over a field `K`, every `KComplex K` is chain-homotopy-equivalent to its zero-differential
cohomology complex `cohomComplex C`! -/
structure FieldComplexSplit (C : KComplex.{u, v} K) where
  sect : KChainMap (cohomComplex C) C
  retract : KChainMap C (cohomComplex C)
  retract_comp_sect : retract.comp sect = KChainMap.id (cohomComplex C)
  sect_comp_retract : KHomotopy (sect.comp retract) (KChainMap.id C)
  retract_on_cycles : ∀ (n : ℤ) (x : C.obj n) (hx : C.d n x = 0),
    retract.f n x = C.mkH n x hx

/-- Construct a `FieldComplexSplit C` for any `KComplex K` over a field `K`. -/
def fieldComplexSplit (C : KComplex.{u, v} K) : FieldComplexSplit C := by
  classical
  -- Step 1: Split `C.obj n = C.cycles n ⊕ S n` via `Submodule.exists_isCompl`.
  have hS : ∀ n : ℤ, ∃ S : Submodule K (C.obj n), IsCompl (C.cycles n) S :=
    fun n => Submodule.exists_isCompl (C.cycles n)
  choose S hS_compl using hS
  -- Step 2: Split `C.cycles n = (C.boundariesInCycles n) ⊕ Hsub n`.
  have hH : ∀ n : ℤ, ∃ Hsub : Submodule K (C.cycles n), IsCompl (C.boundariesInCycles n) Hsub :=
    fun n => Submodule.exists_isCompl (C.boundariesInCycles n)
  choose Hsub hH_compl using hH
  -- Projection `projZ n : C.obj n →ₗ[K] C.cycles n` along `S n`:
  let projZ : ∀ n : ℤ, C.obj n →ₗ[K] C.cycles n := fun n =>
    (C.cycles n).projectionOnto (S n) (hS_compl n)
  let projS : ∀ n : ℤ, C.obj n →ₗ[K] S n := fun n =>
    (S n).projectionOnto (C.cycles n) (hS_compl n).symm
  -- Decomposition `x = projZ x + projS x`:
  have hZS_add : ∀ (n : ℤ) (x : C.obj n), (projZ n x : C.obj n) + (projS n x : C.obj n) = x :=
    fun n x => Submodule.projection_add_projection_eq_self (hS_compl n) x
  -- Inside `C.cycles n`, `projB` and `projH`:
  let projB : ∀ n : ℤ, C.cycles n →ₗ[K] C.boundariesInCycles n := fun n =>
    (C.boundariesInCycles n).projectionOnto (Hsub n) (hH_compl n)
  let projH : ∀ n : ℤ, C.cycles n →ₗ[K] Hsub n := fun n =>
    (Hsub n).projectionOnto (C.boundariesInCycles n) (hH_compl n).symm
  have hBH_add : ∀ (n : ℤ) (z : C.cycles n), (projB n z : C.cycles n) + (projH n z : C.cycles n) = z :=
    fun n z => Submodule.projection_add_projection_eq_self (hH_compl n) z
  -- `Hsub n ≃ₗ[K] C.H n` via quotient map:
  let eH : ∀ n : ℤ, Hsub n ≃ₗ[K] C.H n := fun n =>
    LinearEquiv.ofBijective ((C.boundariesInCycles n).mkQ.comp (Hsub n).subtype)
      ⟨fun u v hEq => by
        rw [← sub_eq_zero] at hEq ⊢
        have hmem : (u - v : C.cycles n) ∈ C.boundariesInCycles n := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change (C.boundariesInCycles n).mkQ (u.1 - v.1) = 0
          rw [map_sub]; exact hEq
        have hmemH : (u - v : C.cycles n) ∈ Hsub n := (Hsub n).sub_mem u.2 v.2
        have h0 : (u - v : C.cycles n) = 0 :=
          Submodule.disjoint_def.mp (hH_compl n).disjoint _ hmem hmemH
        exact Subtype.ext h0,
       fun q => by
        induction q using Submodule.Quotient.induction_on with | H z =>
        refine ⟨projH n z, ?_⟩
        change Submodule.Quotient.mk (projH n z : C.cycles n) = Submodule.Quotient.mk z
        rw [Submodule.Quotient.eq]
        have heq : (projH n z : C.cycles n) - z = -(projB n z : C.cycles n) := by
          have h := hBH_add n z
          set b : C.cycles n := (projB n z : C.cycles n)
          set c : C.cycles n := (projH n z : C.cycles n)
          rw [← h]; abel
        rw [heq]; exact Submodule.neg_mem _ (projB n z).2⟩
  -- `S (n - 1) ≃ₗ[K] C.boundariesInCycles n` via `C.dEq (sub_add_cancel n 1)`:
  let dToB : ∀ n : ℤ, S (n - 1) →ₗ[K] C.boundariesInCycles n := fun n =>
    { toFun := fun s => ⟨⟨C.dEq (sub_add_cancel n 1) s.1, C.d_dEq (sub_add_cancel n 1) s.1⟩,
        ⟨s.1, rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ => Subtype.ext (Subtype.ext (map_smul _ _ _)) }
  let eSB : ∀ n : ℤ, S (n - 1) ≃ₗ[K] C.boundariesInCycles n := fun n =>
    LinearEquiv.ofBijective (dToB n)
      ⟨fun s₁ s₂ hEq => by
        have hd : C.dEq (sub_add_cancel n 1) (s₁.1 - s₂.1) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact congrArg (fun b => b.1.1) hEq
        have hcyc : s₁.1 - s₂.1 ∈ C.cycles (n - 1) := by
          have haux : ∀ (i j : ℤ) (hij : i + 1 = j) (v : C.obj i),
              C.dEq hij v = 0 → C.d i v = 0 := by intro i j hij v hv; subst hij; exact hv
          exact haux (n - 1) n (sub_add_cancel n 1) _ hd
        have hs : s₁.1 - s₂.1 ∈ S (n - 1) := (S (n - 1)).sub_mem s₁.2 s₂.2
        have h0 : s₁.1 - s₂.1 = 0 :=
          Submodule.disjoint_def.mp (hS_compl (n - 1)).disjoint _ hcyc hs
        exact Subtype.ext (sub_eq_zero.mp h0),
       fun b => by
        obtain ⟨y, hy⟩ : b.1.1 ∈ C.boundaries n := b.2
        refine ⟨projS (n - 1) y, Subtype.ext (Subtype.ext ?_)⟩
        change C.dEq (sub_add_cancel n 1) (projS (n - 1) y : C.obj (n - 1)) = b.1.1
        have hdz : C.dEq (sub_add_cancel n 1) (projZ (n - 1) y : C.obj (n - 1)) = 0 := by
          have haux : ∀ (i j : ℤ) (hij : i + 1 = j) (v : C.obj i),
              C.d i v = 0 → C.dEq hij v = 0 := by intro i j hij v hv; subst hij; exact hv
          exact haux (n - 1) n (sub_add_cancel n 1) _ (projZ (n - 1) y).2
        have hsum := congrArg (C.dEq (sub_add_cancel n 1)) (hZS_add (n - 1) y)
        rw [map_add, hdz, zero_add] at hsum
        exact hsum.trans hy⟩
  -- Section `cohomComplex C → C`:
  let sect : KChainMap (cohomComplex C) C :=
    { f := fun n => (C.cycles n).subtype.comp ((Hsub n).subtype.comp (eH n).symm.toLinearMap)
      comm := fun n => LinearMap.ext fun (q : C.H n) => by
        change C.d n ((Hsub n).subtype ((eH n).symm q) : C.obj n) =
          (C.cycles (n + 1)).subtype ((Hsub (n + 1)).subtype ((eH (n + 1)).symm 0))
        have h0 : C.d n ((Hsub n).subtype ((eH n).symm q) : C.obj n) = 0 :=
          ((Hsub n).subtype ((eH n).symm q)).2
        rw [h0, map_zero, map_zero, map_zero] }
  -- Retraction `C → cohomComplex C`:
  let retract : KChainMap C (cohomComplex C) :=
    { f := fun n => (C.boundariesInCycles n).mkQ.comp (projZ n)
      comm := fun n => LinearMap.ext fun x => by
        change (0 : C.H (n + 1)) = (C.boundariesInCycles (n + 1)).mkQ (projZ (n + 1) (C.d n x))
        have hdx_cyc : C.d n x ∈ C.cycles (n + 1) := C.d_d n x
        have hpz : projZ (n + 1) (C.d n x) = ⟨C.d n x, hdx_cyc⟩ :=
          Submodule.projectionOnto_apply_left (hS_compl (n + 1)) ⟨C.d n x, hdx_cyc⟩
        rw [hpz]
        symm
        change Submodule.Quotient.mk (⟨C.d n x, hdx_cyc⟩ : C.cycles (n + 1)) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        change C.d n x ∈ C.boundaries (n + 1)
        exact (C.mem_boundaries_succ_iff n (C.d n x)).mpr ⟨x, rfl⟩ }
  -- Contracting homotopy `h n : C.obj n →ₗ[K] C.obj (n - 1)` sending `x ↦ - (eSB n)⁻¹ (projB n (projZ n x))`:
  let hMap : ∀ n : ℤ, C.obj n →ₗ[K] C.obj (n - 1) := fun n =>
    -((S (n - 1)).subtype.comp ((eSB n).symm.toLinearMap.comp ((projB n).comp (projZ n))))
  refine
    { sect := sect
      retract := retract
      retract_comp_sect := by
        apply KChainMap.ext; intro n; refine LinearMap.ext fun (q : C.H n) => ?_
        change (C.boundariesInCycles n).mkQ (projZ n ((Hsub n).subtype ((eH n).symm q) : C.obj n)) = q
        have hpz : projZ n ((Hsub n).subtype ((eH n).symm q) : C.obj n) = (Hsub n).subtype ((eH n).symm q) :=
          Submodule.projectionOnto_apply_left (hS_compl n) ((Hsub n).subtype ((eH n).symm q))
        rw [hpz]
        exact (eH n).apply_symm_apply q
      sect_comp_retract :=
        { h := hMap
          eq := fun n x => by
            -- `sect (retract x) = (projH n (projZ n x) : C.obj n)`!
            have hsr : sect.f n (retract.f n x) = (projH n (projZ n x) : C.obj n) := by
              have hq : retract.f n x = eH n (projH n (projZ n x)) := by
                change Submodule.Quotient.mk (projZ n x) = Submodule.Quotient.mk (projH n (projZ n x) : C.cycles n)
                rw [Submodule.Quotient.eq]
                have heq : projZ n x - (projH n (projZ n x) : C.cycles n) = (projB n (projZ n x) : C.cycles n) := by
                  have h := hBH_add n (projZ n x)
                  set b : C.cycles n := (projB n (projZ n x) : C.cycles n)
                  set c : C.cycles n := (projH n (projZ n x) : C.cycles n)
                  rw [← h]; abel
                rw [heq]; exact (projB n (projZ n x)).2
              change ((Hsub n).subtype ((eH n).symm (retract.f n x)) : C.obj n) = _
              rw [hq, (eH n).symm_apply_apply]; rfl
            -- `dEq (hMap n x) = - (projB n (projZ n x) : C.obj n)`!
            have hdh : C.dEq (sub_add_cancel n 1) (hMap n x) = -(projB n (projZ n x) : C.obj n) := by
              change C.dEq (sub_add_cancel n 1) (-((eSB n).symm (projB n (projZ n x)) : C.obj (n - 1))) = _
              rw [map_neg]
              congr 1
              have happ := (eSB n).apply_symm_apply (projB n (projZ n x))
              exact congrArg (fun b => b.1.1) happ
            -- `objEq (hMap (n + 1) (C.d n x)) = - (projS n x : C.obj n)`!
            have hhd : C.objEq (add_sub_cancel_right n 1) (hMap (n + 1) (C.d n x)) =
                -(projS n x : C.obj n) := by
              have hdx_eq : C.d n x = C.d n (projS n x : C.obj n) := by
                have := congrArg (C.d n) (hZS_add n x)
                rw [map_add, LinearMap.mem_ker.mp (projZ n x).2, zero_add] at this
                exact this.symm
              have hdx_cyc : C.d n x ∈ C.cycles (n + 1) := C.d_d n x
              have hpz : projZ (n + 1) (C.d n x) = ⟨C.d n x, hdx_cyc⟩ :=
                Submodule.projectionOnto_apply_left (hS_compl (n + 1)) ⟨C.d n x, hdx_cyc⟩
              have hmemB : (⟨C.d n x, hdx_cyc⟩ : C.cycles (n + 1)) ∈ C.boundariesInCycles (n + 1) :=
                (C.mem_boundaries_succ_iff n (C.d n x)).mpr ⟨x, rfl⟩
              have hpb : projB (n + 1) ⟨C.d n x, hdx_cyc⟩ = ⟨⟨C.d n x, hdx_cyc⟩, hmemB⟩ :=
                Submodule.projectionOnto_apply_left (hH_compl (n + 1)) ⟨⟨C.d n x, hdx_cyc⟩, hmemB⟩
              let s' : S (n + 1 - 1) :=
                ⟨C.objEq (add_sub_cancel_right n 1).symm (projS n x : C.obj n), by
                  have haux : ∀ (i j : ℤ) (hij : i = j) (v : C.obj i),
                      v ∈ S i → C.objEq hij v ∈ S j := by intro i j hij v hv; subst hij; exact hv
                  exact haux n (n + 1 - 1) (add_sub_cancel_right n 1).symm _ (projS n x).2⟩
              have hesb : eSB (n + 1) s' = ⟨⟨C.d n x, hdx_cyc⟩, hmemB⟩ := by
                apply Subtype.ext; apply Subtype.ext
                change C.dEq (sub_add_cancel (n + 1) 1) (C.objEq (add_sub_cancel_right n 1).symm (projS n x : C.obj n)) =
                  C.d n x
                have haux : ∀ (i j : ℤ) (h1 : i = j) (h2 : j + 1 = i + 1) (v : C.obj i),
                    C.dEq h2 (C.objEq h1 v) = C.d i v := by intro i j h1 h2 v; subst h1; rfl
                exact (haux n (n + 1 - 1) (add_sub_cancel_right n 1).symm _ _).trans hdx_eq.symm
              have hsymm : (eSB (n + 1)).symm ⟨⟨C.d n x, hdx_cyc⟩, hmemB⟩ = s' :=
                (eSB (n + 1)).symm_apply_eq.mpr hesb.symm
              change C.objEq (add_sub_cancel_right n 1)
                  (-((eSB (n + 1)).symm (projB (n + 1) (projZ (n + 1) (C.d n x))) : C.obj (n + 1 - 1))) = _
              rw [hpz, hpb, hsymm, map_neg]
              congr 1
              have haux : ∀ (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : C.obj i),
                  C.objEq h2 (C.objEq h1 v) = v := by intro i j h1 h2 v; subst h1; rfl
              exact haux n (n + 1 - 1) (add_sub_cancel_right n 1).symm (add_sub_cancel_right n 1) (projS n x).1
            change sect.f n (retract.f n x) - x = _
            rw [hsr, hdh, hhd]
            have h1 := congrArg (fun z : C.cycles n => (z : C.obj n)) (hBH_add n (projZ n x))
            have h2 := hZS_add n x
            rw [← h1] at h2
            change ((projB n (projZ n x) : C.obj n) + (projH n (projZ n x) : C.obj n)) +
                (projS n x : C.obj n) = x at h2
            set vb : C.obj n := (projB n (projZ n x) : C.obj n)
            set vh : C.obj n := (projH n (projZ n x) : C.obj n)
            set vs : C.obj n := (projS n x : C.obj n)
            rw [← h2]; abel }
      retract_on_cycles := fun n x hx => by
        change (C.boundariesInCycles n).mkQ (projZ n x) = C.mkH n x hx
        have hpz : projZ n x = ⟨x, hx⟩ :=
          Submodule.projectionOnto_apply_left (hS_compl n) ⟨x, hx⟩
        rw [hpz]; rfl }

theorem kunnethAlgMap_bijective (A B : KComplex.{u, v} K)
    (hA : A.IsNatSupported) (hB : B.IsNatSupported) (n : ℕ) :
    Function.Bijective (kunnethAlgMap A B hA hB n) := by
  let sA := fieldComplexSplit A
  let sB := fieldComplexSplit B
  let φ : KChainMap (tensorComplex (cohomComplex A) (cohomComplex B)) (tensorComplex A B) :=
    tensorChainMap sA.sect sB.sect
  let ψ : KChainMap (tensorComplex A B) (tensorComplex (cohomComplex A) (cohomComplex B)) :=
    tensorChainMap sA.retract sB.retract
  have hψφ : ψ.comp φ = KChainMap.id _ := by
    rw [← tensorChainMap_comp, sA.retract_comp_sect, sB.retract_comp_sect, tensorChainMap_id]
  have hφψ_H : (φ.comp ψ).mapH (Int.ofNat n) = LinearMap.id := by
    have hcomp : φ.comp ψ = (tensorChainMap (sA.sect.comp sA.retract) (KChainMap.id B)).comp
        (tensorChainMap (KChainMap.id A) (sB.sect.comp sB.retract)) := by
      have h1 := tensorChainMap_comp (sA.sect.comp sA.retract) (KChainMap.id A)
        (KChainMap.id B) (sB.sect.comp sB.retract)
      rw [KChainMap.comp_id, KChainMap.id_comp] at h1
      exact (tensorChainMap_comp sA.sect sA.retract sB.sect sB.retract).symm.trans h1
    rw [hcomp, KChainMap.mapH_comp]
    have hL : (tensorChainMap (sA.sect.comp sA.retract) (KChainMap.id B)).mapH (Int.ofNat n) =
        (tensorChainMap (KChainMap.id A) (KChainMap.id B)).mapH (Int.ofNat n) :=
      HodgeComputer.Formal.CechDeRham.kunnethAlgebra_homotopy.{u, v}.mapH_eq_left sA.sect_comp_retract (KChainMap.id B) hA (Int.ofNat n)
    have hR : (tensorChainMap (KChainMap.id A) (sB.sect.comp sB.retract)).mapH (Int.ofNat n) =
        (tensorChainMap (KChainMap.id A) (KChainMap.id B)).mapH (Int.ofNat n) :=
      HodgeComputer.Formal.CechDeRham.kunnethAlgebra_homotopy.{u, v}.mapH_eq_right (KChainMap.id A) sB.sect_comp_retract hB (Int.ofNat n)
    rw [hL, hR, tensorChainMap_id, KChainMap.mapH_id, LinearMap.id_comp]
  have hφ_bij : Function.Bijective (φ.mapH (Int.ofNat n)) :=
    ⟨Function.LeftInverse.injective (g := ψ.mapH (Int.ofNat n)) fun x => by
        have := LinearMap.congr_fun (KChainMap.mapH_comp ψ φ (Int.ofNat n)).symm x
        rw [hψφ, KChainMap.mapH_id] at this; exact this,
     Function.RightInverse.surjective (g := ψ.mapH (Int.ofNat n)) fun y => by
        have := LinearMap.congr_fun (KChainMap.mapH_comp φ ψ (Int.ofNat n)).symm y
        rw [hφψ_H] at this; exact this⟩
  have hd0 : ∀ k : ℤ, (tensorComplex (cohomComplex A) (cohomComplex B)).d k = 0 := by
    intro k; cases k with
    | negSucc _ => ext; rfl
    | ofNat m =>
      refine LinearMap.ext fun (z : (tensorBicomplex (cohomComplex A) (cohomComplex B)).totObj m) => ?_
      funext p q h
      have hd : p + q = m + 1 := h.down
      have hdH0 : ∀ (p' q' : ℕ), (tensorBicomplex (cohomComplex A) (cohomComplex B)).dH p' q' = 0 := fun p' q' => by
        apply TensorProduct.ext'; intro a b
        change ((cohomComplex A).dNat p' a) ⊗ₜ[K] b = 0
        have h0 : (cohomComplex A).dNat p' a = 0 := rfl
        rw [h0, TensorProduct.zero_tmul]
      have hdV0 : ∀ (p' q' : ℕ), (tensorBicomplex (cohomComplex A) (cohomComplex B)).dV p' q' = 0 := fun p' q' => by
        apply TensorProduct.ext'; intro a b
        change a ⊗ₜ[K] ((cohomComplex B).dNat q' b) = 0
        have h0 : (cohomComplex B).dNat q' b = 0 := rfl
        rw [h0, TensorProduct.tmul_zero]
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          change (tensorBicomplex (cohomComplex A) (cohomComplex B)).totD m z 0 (q' + 1) h = 0
          rw [KBicomplex.totD_zero_succ (tensorBicomplex (cohomComplex A) (cohomComplex B)) m q' h z, hdV0]; rfl
      | succ p' =>
        cases q with
        | zero =>
          change (tensorBicomplex (cohomComplex A) (cohomComplex B)).totD m z (p' + 1) 0 h = 0
          rw [KBicomplex.totD_succ_zero (tensorBicomplex (cohomComplex A) (cohomComplex B)) m p' h z, hdH0]; rfl
        | succ q' =>
          change (tensorBicomplex (cohomComplex A) (cohomComplex B)).totD m z (p' + 1) (q' + 1) h = 0
          rw [KBicomplex.totD_succ_succ (tensorBicomplex (cohomComplex A) (cohomComplex B)) m p' q' h z,
              hdH0, hdV0]; simp
  let e0 := H_equiv_of_d_eq_zero (tensorComplex (cohomComplex A) (cohomComplex B)) hd0 (Int.ofNat n)
  -- Show `kunnethAlgMap = φ.mapH (Int.ofNat n) ∘ e0.symm`:
  have hEq : kunnethAlgMap A B hA hB n = (φ.mapH (Int.ofNat n)).comp e0.symm.toLinearMap := by
    refine LinearMap.ext fun (z : (tensorBicomplex (cohomComplex A) (cohomComplex B)).totObj n) => ?_
    let term : Fin (n + 1) → (tensorComplex (cohomComplex A) (cohomComplex B)).obj (Int.ofNat n) := fun p =>
      (tensorComplex (cohomComplex A) (cohomComplex B)).objEq
        (show Int.ofNat (p.1 + (n - p.1)) = Int.ofNat n by congr 1; omega)
        (tensorSingle p.1 (n - p.1) (z p.1 (n - p.1) ⟨by omega⟩))
    have hz_decomp : (z : (tensorComplex (cohomComplex A) (cohomComplex B)).obj (Int.ofNat n)) =
        ∑ p : Fin (n + 1), term p := by
      funext a b hab
      have ha_lt : a < n + 1 := by have := hab.down; omega
      have htr : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
          (v : (tensorBicomplex (cohomComplex A) (cohomComplex B)).totObj k₁)
          (p'' q'' : ℕ) (h : PLift (p'' + q'' = k₂)),
          ((tensorComplex (cohomComplex A) (cohomComplex B)).objEq (congrArg Int.ofNat hk) v) p'' q'' h =
            v p'' q'' ⟨h.down.trans hk.symm⟩ := by intro k₁ k₂ hk v p'' q'' h; subst hk; rfl
      have hsum_eval : ∀ (S : Finset (Fin (n + 1))),
          (∑ p ∈ S, term p) a b hab = ∑ p ∈ S, (term p) a b hab := by
        intro S
        induction S using Finset.cons_induction with
        | empty => rfl
        | cons x s hx ih => simp only [Finset.sum_cons]; exact congrArg (_ + ·) ih
      rw [hsum_eval, Finset.sum_eq_single ⟨a, ha_lt⟩]
      · dsimp only [term]
        rw [htr (a + (n - a)) n (by omega)]
        dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
        have hb_eq : b = n - a := by have := hab.down; omega
        subst hb_eq; simp only [↓reduceDIte]
      · intro p _ hpne
        dsimp only [term]
        rw [htr (p.1 + (n - p.1)) n (by omega)]
        dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
        have hne : a ≠ p.1 := fun h => hpne (Fin.ext h.symm)
        simp only [hne, ↓reduceDIte]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    change kunnethAlgMap A B hA hB n z = φ.mapH (Int.ofNat n) (e0.symm z)
    conv_rhs => rw [hz_decomp]
    rw [map_sum e0.symm, map_sum (φ.mapH (Int.ofNat n))]
    change ∑ p : Fin (n + 1), _ = ∑ p : Fin (n + 1), _
    refine Finset.sum_congr rfl fun p _ => ?_
    let sMap : A.H (Int.ofNat p.1) ⊗[K] B.H (Int.ofNat (n - p.1)) →ₗ[K]
        (tensorComplex (cohomComplex A) (cohomComplex B)).obj (Int.ofNat n) :=
      ((tensorComplex (cohomComplex A) (cohomComplex B)).objEq
        (show Int.ofNat (p.1 + (n - p.1)) = Int.ofNat n by congr 1; omega)).toLinearMap.comp
        (tensorSingle (A := cohomComplex A) (B := cohomComplex B) p.1 (n - p.1) :
          A.H (Int.ofNat p.1) ⊗[K] B.H (Int.ofNat (n - p.1)) →ₗ[K]
            (tensorComplex (cohomComplex A) (cohomComplex B)).obj (Int.ofNat (p.1 + (n - p.1))))
    have hpt : ∀ (v : A.H (Int.ofNat p.1) ⊗[K] B.H (Int.ofNat (n - p.1))),
        (tensorComplex A B).H_equiv (show Int.ofNat (p.1 + (n - p.1)) = Int.ofNat n by congr 1; omega)
          (tensorCohomPair A B hA hB p.1 (n - p.1) v) =
        φ.mapH (Int.ofNat n) (e0.symm (sMap v)) := by
      intro v
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h1 h2 =>
        rw [map_add (tensorCohomPair A B hA hB p.1 (n - p.1)), map_add, h1, h2,
            map_add sMap, map_add e0.symm, map_add (φ.mapH (Int.ofNat n))]
      | tmul α β =>
        have hsecA_cyc : A.d (Int.ofNat p.1) (sA.sect.f (Int.ofNat p.1) α) = 0 := by
          rw [sA.sect.comm_apply]; exact map_zero _
        have hsecB_cyc : B.d (Int.ofNat (n - p.1)) (sB.sect.f (Int.ofNat (n - p.1)) β) = 0 := by
          rw [sB.sect.comm_apply]; exact map_zero _
        have hα : A.mkH (Int.ofNat p.1) (sA.sect.f (Int.ofNat p.1) α) hsecA_cyc = α := by
          rw [← sA.retract_on_cycles]
          exact LinearMap.congr_fun (congrArg (fun f => f.f (Int.ofNat p.1)) sA.retract_comp_sect) α
        have hβ : B.mkH (Int.ofNat (n - p.1)) (sB.sect.f (Int.ofNat (n - p.1)) β) hsecB_cyc = β := by
          rw [← sB.retract_on_cycles]
          exact LinearMap.congr_fun (congrArg (fun f => f.f (Int.ofNat (n - p.1))) sB.retract_comp_sect) β
        conv_lhs => rw [← hα, ← hβ, tensorCohomPair_mkH]
        have haux : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
            (w : (tensorComplex (cohomComplex A) (cohomComplex B)).obj (Int.ofNat k₁))
            (hw1 : (tensorComplex (cohomComplex A) (cohomComplex B)).d (Int.ofNat k₁) w = 0)
            (hw2 : (tensorComplex A B).d (Int.ofNat k₁) (φ.f (Int.ofNat k₁) w) = 0),
            (tensorComplex A B).H_equiv (congrArg Int.ofNat hk)
              ((tensorComplex A B).mkH (Int.ofNat k₁) (φ.f (Int.ofNat k₁) w) hw2) =
            φ.mapH (Int.ofNat k₂)
              ((H_equiv_of_d_eq_zero (tensorComplex (cohomComplex A) (cohomComplex B)) hd0 (Int.ofNat k₂)).symm
                ((tensorComplex (cohomComplex A) (cohomComplex B)).objEq (congrArg Int.ofNat hk) w)) := by
          intro k₁ k₂ hk w hw1 hw2
          subst hk
          change (tensorComplex A B).mkH (Int.ofNat k₁) (φ.f (Int.ofNat k₁) w) hw2 = _
          have he0 : (H_equiv_of_d_eq_zero (tensorComplex (cohomComplex A) (cohomComplex B)) hd0 (Int.ofNat k₁)).symm w =
              (tensorComplex (cohomComplex A) (cohomComplex B)).mkH (Int.ofNat k₁) w hw1 := by
            apply (H_equiv_of_d_eq_zero _ hd0 (Int.ofNat k₁)).injective
            rw [LinearEquiv.apply_symm_apply]; rfl
          rw [KComplex.objEq_refl, LinearEquiv.refl_apply, he0, KChainMap.mapH_mkH]
        let t0 : (tensorComplex (cohomComplex A) (cohomComplex B)).obj (Int.ofNat (p.1 + (n - p.1))) :=
          tensorSingle p.1 (n - p.1) (α ⊗ₜ[K] β)
        have hφ_single : φ.f (Int.ofNat (p.1 + (n - p.1))) t0 =
            tensorSingle p.1 (n - p.1) (sA.sect.f (Int.ofNat p.1) α ⊗ₜ[K] sB.sect.f (Int.ofNat (n - p.1)) β) := by
          funext a b hab
          change TensorProduct.map (sA.sect.f (Int.ofNat a)) (sB.sect.f (Int.ofNat b))
              (tensorSingle p.1 (n - p.1) (α ⊗ₜ[K] β) a b hab) = _
          dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with hp hq
          · subst hp; subst hq; simp
          · simp
          · simp
        have hv1 : (tensorComplex (cohomComplex A) (cohomComplex B)).d (Int.ofNat (p.1 + (n - p.1))) t0 = 0 := by
          rw [hd0]; rfl
        have hv2 : (tensorComplex A B).d (Int.ofNat (p.1 + (n - p.1))) (φ.f (Int.ofNat (p.1 + (n - p.1))) t0) = 0 := by
          rw [φ.comm_apply, hv1, map_zero]
        have hres := haux (p.1 + (n - p.1)) n (by omega) t0 hv1 hv2
        change (tensorComplex A B).H_equiv _ _ = φ.mapH (Int.ofNat n)
          ((H_equiv_of_d_eq_zero (tensorComplex (cohomComplex A) (cohomComplex B)) hd0 (Int.ofNat n)).symm
            ((tensorComplex (cohomComplex A) (cohomComplex B)).objEq _ t0))
        rw [← hres]
        congr 1
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1; apply Subtype.ext; exact hφ_single.symm
    exact hpt (z p.1 (n - p.1) ⟨by omega⟩)
  rw [hEq]
  exact hφ_bij.comp e0.symm.bijective

/-- **Algebraic Künneth Isomorphism over a Field `K`:**
`(∀ p q, PLift (p + q = n) → H^p(A) ⊗_K H^q(B)) ≃ₗ[K] H^n(A ⊗_K B)`. -/
def kunnethAlgEquiv (A B : KComplex.{u, v} K) (hA : A.IsNatSupported) (hB : B.IsNatSupported)
    (n : ℕ) :
    (tensorBicomplex (cohomComplex A) (cohomComplex B)).totObj n ≃ₗ[K]
      (tensorComplex A B).H (Int.ofNat n) :=
  LinearEquiv.ofBijective (kunnethAlgMap A B hA hB n) (kunnethAlgMap_bijective A B hA hB n)

/-- Naturality of `kunnethAlgMap` with respect to chain maps `φ : A₁ → A₂`, `ψ : B₁ → B₂`. -/
lemma kunnethAlgMap_natural {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (hA₁ : A₁.IsNatSupported) (hB₁ : B₁.IsNatSupported)
    (hA₂ : A₂.IsNatSupported) (hB₂ : B₂.IsNatSupported)
    (φ : KChainMap A₁ A₂) (ψ : KChainMap B₁ B₂) (n : ℕ)
    (z : (tensorBicomplex (cohomComplex A₁) (cohomComplex B₁)).totObj n) :
    (tensorChainMap φ ψ).mapH (Int.ofNat n) (kunnethAlgMap A₁ B₁ hA₁ hB₁ n z) =
      kunnethAlgMap A₂ B₂ hA₂ hB₂ n
        (fun p q h => TensorProduct.map (φ.mapH (Int.ofNat p)) (ψ.mapH (Int.ofNat q)) (z p q h)) := by
  change (tensorChainMap φ ψ).mapH (Int.ofNat n) (∑ p : Fin (n + 1), _) = ∑ p : Fin (n + 1), _
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hcomm_H : ∀ (i j : ℤ) (hij : i = j) (v : (tensorComplex A₁ B₁).H i),
      (tensorChainMap φ ψ).mapH j ((tensorComplex A₁ B₁).H_equiv hij v) =
        (tensorComplex A₂ B₂).H_equiv hij ((tensorChainMap φ ψ).mapH i v) := by
    intro i j hij v; subst hij; rfl
  rw [hcomm_H]
  congr 1
  have hpt : ∀ (v : A₁.H (Int.ofNat p.1) ⊗[K] B₁.H (Int.ofNat (n - p.1))),
      (tensorChainMap φ ψ).mapH (Int.ofNat (p.1 + (n - p.1)))
        (tensorCohomPair A₁ B₁ hA₁ hB₁ p.1 (n - p.1) v) =
      tensorCohomPair A₂ B₂ hA₂ hB₂ p.1 (n - p.1)
        (TensorProduct.map (φ.mapH (Int.ofNat p.1)) (ψ.mapH (Int.ofNat (n - p.1))) v) := by
    intro v
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h1 h2 => simp only [map_add, h1, h2]
    | tmul α β =>
      induction α using Submodule.Quotient.induction_on with | H a =>
      induction β using Submodule.Quotient.induction_on with | H b =>
      have ha : A₁.d (Int.ofNat p.1) a.1 = 0 := a.2
      have hb : B₁.d (Int.ofNat (n - p.1)) b.1 = 0 := b.2
      change (tensorChainMap φ ψ).mapH (Int.ofNat (p.1 + (n - p.1)))
          (tensorCohomPair A₁ B₁ hA₁ hB₁ p.1 (n - p.1)
            (A₁.mkH (Int.ofNat p.1) a.1 ha ⊗ₜ B₁.mkH (Int.ofNat (n - p.1)) b.1 hb)) =
        tensorCohomPair A₂ B₂ hA₂ hB₂ p.1 (n - p.1)
          (φ.mapH (Int.ofNat p.1) (A₁.mkH (Int.ofNat p.1) a.1 ha) ⊗ₜ
           ψ.mapH (Int.ofNat (n - p.1)) (B₁.mkH (Int.ofNat (n - p.1)) b.1 hb))
      rw [tensorCohomPair_mkH, KChainMap.mapH_mkH, KChainMap.mapH_mkH]
      let t1 : (tensorComplex A₁ B₁).obj (Int.ofNat (p.1 + (n - p.1))) :=
        tensorSingle p.1 (n - p.1) (a.1 ⊗ₜ b.1)
      have hdt1 : (tensorComplex A₁ B₁).d (Int.ofNat (p.1 + (n - p.1))) t1 = 0 := by
        change (tensorBicomplex A₁ B₁).totD (p.1 + (n - p.1)) (tensorSingle p.1 (n - p.1) (a.1 ⊗ₜ b.1)) = 0
        rw [tensorSingle_totD]
        have hda : A₁.dNat p.1 a.1 = 0 := ha
        have hdb : B₁.dNat (n - p.1) b.1 = 0 := hb
        funext p' q' h
        change (if hp : p' = p.1 + 1 then if hq : q' = n - p.1 then hp ▸ hq ▸ (A₁.dNat p.1 a.1 ⊗ₜ[K] b.1) else 0 else 0 :
            A₁.obj (Int.ofNat p') ⊗[K] B₁.obj (Int.ofNat q')) +
          (-1 : ℤ) ^ p.1 • (if hp : p' = p.1 then if hq : q' = (n - p.1) + 1 then hp ▸ hq ▸ (a.1 ⊗ₜ[K] B₁.dNat (n - p.1) b.1) else 0 else 0 :
            A₁.obj (Int.ofNat p') ⊗[K] B₁.obj (Int.ofNat q')) = 0
        rw [hda, hdb, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
        have h1 : (if hp : p' = p.1 + 1 then if hq : q' = n - p.1 then hp ▸ hq ▸ (0 : A₁.obj (Int.ofNat (p.1 + 1)) ⊗[K] B₁.obj (Int.ofNat (n - p.1))) else 0 else 0 :
            A₁.obj (Int.ofNat p') ⊗[K] B₁.obj (Int.ofNat q')) = 0 := by
          by_cases hp : p' = p.1 + 1
          · subst hp; by_cases hq : q' = n - p.1
            · subst hq; simp
            · simp [hq]
          · simp [hp]
        have h2 : (if hp : p' = p.1 then if hq : q' = (n - p.1) + 1 then hp ▸ hq ▸ (0 : A₁.obj (Int.ofNat p.1) ⊗[K] B₁.obj (Int.ofNat ((n - p.1) + 1))) else 0 else 0 :
            A₁.obj (Int.ofNat p') ⊗[K] B₁.obj (Int.ofNat q')) = 0 := by
          by_cases hp : p' = p.1
          · subst hp; by_cases hq : q' = (n - p.1) + 1
            · subst hq; simp
            · simp [hq]
          · simp [hp]
        rw [h1, h2, smul_zero, add_zero]
      change (tensorChainMap φ ψ).mapH (Int.ofNat (p.1 + (n - p.1)))
          ((tensorComplex A₁ B₁).mkH (Int.ofNat (p.1 + (n - p.1))) t1 hdt1) =
        tensorCohomPair A₂ B₂ hA₂ hB₂ p.1 (n - p.1)
          (A₂.mkH (Int.ofNat p.1) (φ.f (Int.ofNat p.1) a.1) _ ⊗ₜ
           B₂.mkH (Int.ofNat (n - p.1)) (ψ.f (Int.ofNat (n - p.1)) b.1) _)
      rw [KChainMap.mapH_mkH, tensorCohomPair_mkH]
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; apply Subtype.ext
      funext p' q' h
      change TensorProduct.map (φ.f (Int.ofNat p')) (ψ.f (Int.ofNat q'))
          (tensorSingle p.1 (n - p.1) (a.1 ⊗ₜ b.1) p' q' h) = _
      dsimp only [tensorSingle, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hp hq
      · subst hp; subst hq; simp
      · simp
      · simp
  exact hpt (z p.1 (n - p.1) ⟨by omega⟩)

/-- Over a field `K`, tensoring two quasi-isomorphisms of non-negatively supported complexes yields
a quasi-isomorphism! -/
theorem tensorChainMap_isQuasiIso {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (hA₁ : A₁.IsNatSupported) (hB₁ : B₁.IsNatSupported)
    (hA₂ : A₂.IsNatSupported) (hB₂ : B₂.IsNatSupported)
    {φ : KChainMap A₁ A₂} {ψ : KChainMap B₁ B₂}
    (hφ : φ.IsQuasiIso) (hψ : ψ.IsQuasiIso) :
    (tensorChainMap φ ψ).IsQuasiIso := fun n => by
  cases n with
  | negSucc k =>
    have h1 : Subsingleton ((tensorComplex A₁ B₁).H (Int.negSucc k)) := by
      refine ⟨fun x y => ?_⟩
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      congr 1; apply Subtype.ext; exact PUnit.ext _ _
    have h2 : Subsingleton ((tensorComplex A₂ B₂).H (Int.negSucc k)) := by
      refine ⟨fun x y => ?_⟩
      induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      congr 1; apply Subtype.ext; exact PUnit.ext _ _
    exact ⟨fun _ _ _ => @Subsingleton.elim _ h1 _ _,
           fun _ => ⟨0, @Subsingleton.elim _ h2 _ _⟩⟩
  | ofNat m =>
    let eH : (tensorBicomplex (cohomComplex A₁) (cohomComplex B₁)).totObj m ≃ₗ[K]
        (tensorBicomplex (cohomComplex A₂) (cohomComplex B₂)).totObj m :=
      { toFun := fun z p q h =>
          TensorProduct.congr (hφ.equiv (Int.ofNat p)) (hψ.equiv (Int.ofNat q)) (z p q h)
        invFun := fun w p q h =>
          (TensorProduct.congr (hφ.equiv (Int.ofNat p)) (hψ.equiv (Int.ofNat q))).symm (w p q h)
        left_inv := fun z => by funext p q h; exact LinearEquiv.symm_apply_apply _ _
        right_inv := fun w => by funext p q h; exact LinearEquiv.apply_symm_apply _ _
        map_add' := fun _ _ => by
          funext p q h; exact map_add (TensorProduct.congr (hφ.equiv (Int.ofNat p)) (hψ.equiv (Int.ofNat q))) _ _
        map_smul' := fun r _ => by
          funext p q h; exact map_smul (TensorProduct.congr (hφ.equiv (Int.ofNat p)) (hψ.equiv (Int.ofNat q))) r _ }
    have hEq : (tensorChainMap φ ψ).mapH (Int.ofNat m) =
        ((kunnethAlgEquiv A₂ B₂ hA₂ hB₂ m).toLinearMap.comp eH.toLinearMap).comp
          (kunnethAlgEquiv A₁ B₁ hA₁ hB₁ m).symm.toLinearMap := by
      apply LinearMap.ext; intro x
      obtain ⟨z, rfl⟩ := (kunnethAlgEquiv A₁ B₁ hA₁ hB₁ m).surjective x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      exact kunnethAlgMap_natural hA₁ hB₁ hA₂ hB₂ φ ψ m z
    rw [hEq]
    exact ((kunnethAlgEquiv A₂ B₂ hA₂ hB₂ m).bijective.comp eH.bijective).comp
      (kunnethAlgEquiv A₁ B₁ hA₁ hB₁ m).symm.bijective

end FieldKunnethProof

end HodgeComputer.CechDeRham

end

universe u v

theorem solution : HodgeComputer.CechDeRham.KunnethAlgebraFieldBundle.{u, v} where
  kunnethAlgMap_bijective := @HodgeComputer.CechDeRham.kunnethAlgMap_bijective.{u, v}
  kunnethAlgMap_natural := @HodgeComputer.CechDeRham.kunnethAlgMap_natural.{u, v}
  tensorChainMap_isQuasiIso := @HodgeComputer.CechDeRham.tensorChainMap_isQuasiIso.{u, v}
