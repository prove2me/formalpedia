-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.complex_doubleCech_laws
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:03:07.98858+00:00
-- url     : https://prove2.me/submissions/a6e2059d-2bf5-4693-a447-5e811ad72b70

import Definitions.hex_e5.hex_d2.Def_HodgeComputerFormal_CechDeRham_Complex1

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section DoubleCechLawsProof

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

lemma doubleCechBicomplex_dH_dH (U V : FinAffineCover X) (r b : ℕ) :
    (doubleCechDH sX U V (r + 1) b).comp (doubleCechDH sX U V r b) = 0 := by
  refine LinearMap.ext fun x => ?_
  funext p a h α β
  -- For each fixed `β`, `doubleCechDH` is literally `totD` of the Čech–de Rham bicomplex
  -- of the open family `i ↦ U.open_ i ⊓ V.inter β`!
  let fam : Fin U.m → X.Opens := fun i => U.open_ i ⊓ V.inter β
  let Bβ : KBicomplex.{u, u} K :=
    { obj := fun p' a' => cechObj sX fam p' a'
      dH := fun p' a' =>
        { toFun := fun c γ => deRhamDiff K (Sec sX (opensInter fam γ)) p' (c γ)
          map_add' := fun _ _ => by funext γ; exact map_add _ _ _
          map_smul' := fun r c => by
            funext γ; exact map_smul (deRhamDiff K (Sec sX (opensInter fam γ)) p') r (c γ) }
      dV := fun p' a' => cechDiff sX fam p' a'
      dH_dH := fun p' a' => LinearMap.ext fun c => by
        funext γ; exact LinearMap.congr_fun (deRhamDiff_comp_eq_zero K _ p') (c γ)
      dV_dV := fun p' a' => cechDiff_comp_cechDiff sX fam p' a'
      comm := fun p' a' => LinearMap.ext fun c => by
        funext γ
        change ∑ k : Fin (a' + 2), (-1 : ℤ) ^ k.1 •
            deRhamSecRes sX (opensInter_le_face fam γ k) (p' + 1)
              (deRhamDiff K _ p' (c (γ ∘ k.succAbove))) =
          deRhamDiff K _ p' (∑ k : Fin (a' + 2), (-1 : ℤ) ^ k.1 •
            deRhamSecRes sX (opensInter_le_face fam γ k) p' (c (γ ∘ k.succAbove)))
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [map_zsmul, deRhamMap_diff] }
  let xβ : Bβ.totObj r := fun p' a' h' γ =>
    deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) p'
      (x p' a' h' γ β)
  have hstep : ∀ (n : ℕ) (y : doubleCechObj sX U V n b)
      (p' a' : ℕ) (h' : PLift (p' + a' = n + 1)) (γ : Fin (a' + 1) → Fin U.m),
      deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) p'
        (doubleCechDH sX U V n b y p' a' h' γ β) =
      Bβ.totD n (show Bβ.totObj n from fun p'' a'' h'' δ =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) δ)) p''
          (y p'' a'' h'' δ β)) p' a' h' γ := by
    intro n y p' a' h' γ
    let yβ : Bβ.totObj n := fun p'' a'' h'' δ =>
      deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) δ)) p'' (y p'' a'' h'' δ β)
    change deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) p'
        (doubleCechDH sX U V n b y p' a' h' γ β) = Bβ.totD n yβ p' a' h' γ
    cases p' with
    | zero =>
      cases a' with
      | zero =>
        change deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) 0 0 =
          (0 : deRhamSec sX (opensInter fam γ) 0) + (0 : deRhamSec sX (opensInter fam γ) 0)
        rw [map_zero, add_zero]
      | succ a'' =>
        have h'' : 0 + a'' = n := by have := h'.down; omega
        rw [congrFun (Bβ.totD_zero_succ n a'' h' yβ) γ]
        change deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) 0
            (∑ i : Fin (a'' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ γ i)) 0
                (y 0 a'' ⟨h''⟩ (γ ∘ i.succAbove) β)) =
          ∑ i : Fin (a'' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (opensInter_le_face fam γ i) 0
              (deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) (γ ∘ i.succAbove))) 0
                (y 0 a'' ⟨h''⟩ (γ ∘ i.succAbove) β))
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
    | succ p'' =>
      cases a' with
      | zero =>
        have h'' : p'' + 0 = n := by have := h'.down; omega
        rw [congrFun (Bβ.totD_succ_zero n p'' h' yβ) γ]
        change deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) (p'' + 1)
            (deRhamDiff K _ p'' (y p'' 0 ⟨h''⟩ γ β)) =
          deRhamDiff K _ p''
            (deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) p''
              (y p'' 0 ⟨h''⟩ γ β))
        exact deRhamMap_diff _ p'' _
      | succ a'' =>
        have h1 : p'' + (a'' + 1) = n := by have := h'.down; omega
        have h2 : (p'' + 1) + a'' = n := by have := h'.down; omega
        rw [congrFun (Bβ.totD_succ_succ n p'' a'' h' yβ) γ]
        change deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) (p'' + 1)
            (deRhamDiff K _ p'' (y p'' (a'' + 1) ⟨h1⟩ γ β) +
              (-1 : ℤ) ^ (p'' + 1) • ∑ i : Fin (a'' + 2), (-1 : ℤ) ^ i.1 •
                deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ γ i))
                  (p'' + 1) (y (p'' + 1) a'' ⟨h2⟩ (γ ∘ i.succAbove) β)) =
          deRhamDiff K _ p''
              (deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) γ)) p''
                (y p'' (a'' + 1) ⟨h1⟩ γ β)) +
            (-1 : ℤ) ^ (p'' + 1) • ∑ i : Fin (a'' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (opensInter_le_face fam γ i) (p'' + 1)
                (deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) (γ ∘ i.succAbove)))
                  (p'' + 1) (y (p'' + 1) a'' ⟨h2⟩ (γ ∘ i.succAbove) β))
        rw [map_add, deRhamMap_diff, map_zsmul, map_sum]
        congr 2
        refine Finset.sum_congr rfl fun i _ => by
          rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  have hdd : Bβ.totD (r + 1) (Bβ.totD r xβ) p a h α = 0 := by
    have := LinearMap.congr_fun (Bβ.totD_comp_totD r) xβ
    exact congrFun (congrFun (congrFun (congrFun this p) a) h) α
  have h1 : deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) α)) p
      (doubleCechDH sX U V (r + 1) b (doubleCechDH sX U V r b x) p a h α β) = 0 := by
    rw [hstep (r + 1) (doubleCechDH sX U V r b x) p a h α]
    have heq : (fun p'' a'' h'' δ =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) δ)) p''
          (doubleCechDH sX U V r b x p'' a'' h'' δ β)) = Bβ.totD r xβ := by
      funext p'' a'' h'' δ
      exact hstep r x p'' a'' h'' δ
    rw [heq, hdd]
  have h2 := congrArg
    (deRhamSecRes sX (le_of_eq (opensInter_inf_right U.open_ (V.inter β) α).symm) p) h1
  change _ = (0 : deRhamSec sX (U.inter α ⊓ V.inter β) p)
  simpa [deRhamSecRes_comp_apply, deRhamSecRes_id] using h2

lemma doubleCechBicomplex_dV_dV (U V : FinAffineCover X) (r b : ℕ) :
    (doubleCechDV sX U V r (b + 1)).comp (doubleCechDV sX U V r b) = 0 := by
  refine LinearMap.ext fun x => ?_
  funext p a h α β
  let fam : Fin V.m → X.Opens := fun j => U.inter α ⊓ V.open_ j
  let xα : cechObj sX fam p b := fun β' =>
    deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β')) p (x p a h α β')
  have hdd := congrFun (LinearMap.congr_fun (cechDiff_comp_cechDiff sX fam p b) xα) β
  have htr := congrArg
    (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p) hdd
  change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p 0 at htr
  rw [map_zero] at htr
  change _ = (0 : deRhamSec sX (U.inter α ⊓ V.inter β) p)
  rw [← htr]
  change ∑ j : Fin (b + 3), (-1 : ℤ) ^ j.1 •
      deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
        (∑ i : Fin (b + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ (β ∘ j.succAbove) i)) p
            (x p a h α ((β ∘ j.succAbove) ∘ i.succAbove))) =
    deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_ β).symm) p
      (∑ j : Fin (b + 3), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (opensInter_le_face fam β j) p
          (∑ i : Fin (b + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (opensInter_le_face fam (β ∘ j.succAbove) i) p
              (deRhamSecRes sX (le_of_eq (opensInter_inf_left (U.inter α) V.open_
                ((β ∘ j.succAbove) ∘ i.succAbove))) p
                  (x p a h α ((β ∘ j.succAbove) ∘ i.succAbove)))))
  simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
  simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]

lemma doubleCechBicomplex_comm (U V : FinAffineCover X) (r b : ℕ) :
    (doubleCechDV sX U V (r + 1) b).comp (doubleCechDH sX U V r b) =
      (doubleCechDH sX U V r (b + 1)).comp (doubleCechDV sX U V r b) := by
  refine LinearMap.ext fun x => ?_
  funext p a h α β
  cases p with
  | zero =>
    cases a with
    | zero =>
      change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) 0 0 =
        (0 : deRhamSec sX (U.inter α ⊓ V.inter β) 0)
      exact Finset.sum_eq_zero fun j _ => by rw [map_zero, smul_zero]
    | succ a' =>
      have h' : 0 + a' = r := by have := h.down; omega
      change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) 0
            (∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter (β ∘ j.succAbove))
                (opensInter_le_face U.open_ α i)) 0
                  (x 0 a' ⟨h'⟩ (α ∘ i.succAbove) (β ∘ j.succAbove))) =
        ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
            (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
              deRhamSecRes sX (inf_le_inf_left (U.inter (α ∘ i.succAbove))
                (opensInter_le_face V.open_ β j)) 0
                  (x 0 a' ⟨h'⟩ (α ∘ i.succAbove) (β ∘ j.succAbove)))
      simp_rw [map_sum, map_zsmul, Finset.smul_sum, deRhamSecRes_comp_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [smul_comm]
  | succ p' =>
    cases a with
    | zero =>
      have h' : p' + 0 = r := by have := h.down; omega
      change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) (p' + 1)
            (deRhamDiff K _ p' (x p' 0 ⟨h'⟩ α (β ∘ j.succAbove))) =
        deRhamDiff K _ p' (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p'
            (x p' 0 ⟨h'⟩ α (β ∘ j.succAbove)))
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_zsmul, deRhamMap_diff]
    | succ a' =>
      have h1 : p' + (a' + 1) = r := by have := h.down; omega
      have h2 : (p' + 1) + a' = r := by have := h.down; omega
      change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) (p' + 1)
            (deRhamDiff K _ p' (x p' (a' + 1) ⟨h1⟩ α (β ∘ j.succAbove)) +
              (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
                deRhamSecRes sX (inf_le_inf_right (V.inter (β ∘ j.succAbove))
                  (opensInter_le_face U.open_ α i)) (p' + 1)
                    (x (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove) (β ∘ j.succAbove))) =
        deRhamDiff K _ p' (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p'
              (x p' (a' + 1) ⟨h1⟩ α (β ∘ j.succAbove))) +
          (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) (p' + 1)
              (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
                deRhamSecRes sX (inf_le_inf_left (U.inter (α ∘ i.succAbove))
                  (opensInter_le_face V.open_ β j)) (p' + 1)
                    (x (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove) (β ∘ j.succAbove)))
      simp_rw [map_add, smul_add, Finset.sum_add_distrib, map_sum, map_zsmul, deRhamMap_diff]
      congr 1
      simp_rw [Finset.smul_sum, map_sum, map_zsmul, deRhamSecRes_comp_apply]
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm ((-1 : ℤ) ^ j.1) ((-1 : ℤ) ^ (p' + 1)),
          smul_comm ((-1 : ℤ) ^ j.1) ((-1 : ℤ) ^ i.1)]

end DoubleCechLawsProof

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.DoubleCechLaws.{u} where
  dH_dH := fun sX U V r b => HodgeComputer.CechDeRham.doubleCechBicomplex_dH_dH sX U V r b
  dV_dV := fun sX U V r b => HodgeComputer.CechDeRham.doubleCechBicomplex_dV_dV sX U V r b
  comm := fun sX U V r b => HodgeComputer.CechDeRham.doubleCechBicomplex_comm sX U V r b
