-- Prove2me | solution 1 for ssc_d1_call_reconstruction
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:09.18458+00:00
-- url     : https://prove2.me/submissions/78ef838c-9880-4d86-ba17-83f4b6ba3a1d

import Definitions.hex_f0.hex_38.Def_SscCallRecovery
import Theorems.hex_3e.hex_6c.Thm_ssc_d1_call_coordinate
import Theorems.hex_fe.hex_54.Thm_ssc_d1_call_polynomial
import Theorems.hex_34.hex_5e.Thm_ssc_d1_centered_kernel
import Theorems.hex_e3.hex_e4.Thm_ssc_d1_recover_residues
import Theorems.hex_e0.hex_92.Thm_ssc_d1_rational_residue
import Theorems.hex_17.hex_85.Thm_ssc_d1_linear_substitution


theorem solution {a M : ℕ} (u p ell : ℕ) (hu : 0<u) (uM : u≤M)
    (f : Polynomial ℤ) (mon : f.Monic) (b : Ssc.D1.Grid a)
    (slot : Fin M → Fin M → Option (Ssc.D1.Grid a)) (diag : ∀ i j, slot i j=some b ↔ i=j)
    (left right : (Fin M → Bool) → Ssc.D1.integralTower f ell) :
    let toQ := Ssc.D1.towerTransfer Ssc.D1.dyadicIntegers.subtype f ell
    let toMod := fun v => Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f ell
    let F := Ssc.D1.callPolynomial b slot (toQ ∘ left) (toQ ∘ right)
    let active := (Finset.univ.erase 0).filter (fun t : Ssc.D1.Grid a => 0 < (3*M+u-1)/u*(u-Ssc.D1.gridLevel t))
    ∃ localJets : Ssc.D1.Grid a → Polynomial (Ssc.D1.integralTower f ell),
      (∀ t, (localJets t).natDegree ≤ M*(2*2^a-1) ∧ (localJets t).map toQ =
        F.comp ((Polynomial.C (Ssc.D1.centeredGridRep b t:ℚ) +
          Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X).map (algebraMap ℚ _))) ∧
      ∀ jets : ∀ t, Polynomial (Ssc.D1.modularTower f ell (Ssc.D1.nodePrecision u M p t)),
      (∀ t ∈ active, jets t=(localJets t).map (toMod (Ssc.D1.nodePrecision u M p t))) →
      ∀ j i, Ssc.D1.recoverResidues u M p (Ssc.D1.centeredGridRep b)
        (Ssc.D1.readJetResidues u M p ell mon jets j i) =
        Ssc.D1.towerCoordinate (mon.map _) ell
          (toMod p (Finset.univ.sum (fun x => left x*right x))) j i := by
  classical
  let toQ := Ssc.D1.towerTransfer Ssc.D1.dyadicIntegers.subtype f ell
  let toMod := fun v => Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f ell
  let F := Ssc.D1.callPolynomial b slot (toQ ∘ left) (toQ ∘ right)
  let rep := Ssc.D1.centeredGridRep b
  let shift := fun t => Polynomial.C (rep t:ℚ) + Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X
  let total := Finset.univ.sum (fun x => left x*right x)
  have transfer := ssc_d1_call_coordinate Ssc.D1.dyadicIntegers.subtype f mon ell
  have introCall := ssc_d1_call_polynomial (algebraMap Ssc.D1.dyadicIntegers _) toQ transfer.2.2 b slot diag left right
  obtain ⟨degree,zero,localShift⟩ := introCall
  choose polys polyEq using localShift
  have inj : Function.Injective toQ := transfer.2.1 Subtype.coe_injective
  dsimp only
  refine ⟨polys,?_,?_⟩
  · intro t
    refine ⟨?_,polyEq t⟩
    rw [←Polynomial.natDegree_map_eq_of_injective inj,polyEq]
    refine Polynomial.natDegree_comp_le.trans ?_
    have affine : (shift t).natDegree≤1 := Polynomial.natDegree_add_le_of_degree_le (by simp)
      ((Polynomial.natDegree_C_mul_le ..).trans (by simp))
    exact (Nat.mul_le_mul degree ((Polynomial.natDegree_map_le ..).trans affine)).trans (by simp)
  · intro jets given j i
    let coord := Ssc.D1.coordinateLinear (mon.map (Int.castRingHom ℚ)) ell j i
    let proj := Ssc.D1.projectPolynomial coord F
    let value := Ssc.D1.towerCoordinate (mon.map _) ell total j i
    have deg : proj.natDegree≤M*(2*2^a-1) := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      change coord (F.coeff k)=0
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (degree.trans_lt hk),map_zero]
    have endval : proj.eval 0=(value:ℚ) := by
      rw [←Polynomial.coeff_zero_eq_eval_zero]
      change coord (F.coeff 0)=_
      rw [Polynomial.coeff_zero_eq_eval_zero,zero]
      exact transfer.1 total j i
    have integ : proj.eval 0 ∈ Ssc.D1.dyadicIntegers := endval ▸ value.property
    have dataEq := ssc_d1_recover_residues u M p hu uM rep
      (fun t => (ssc_d1_centered_kernel b b t).1) proj deg integ
      (Ssc.D1.readJetResidues u M p ell mon jets j i)
    have answer : Ssc.D1.recoverResidues u M p rep (Ssc.D1.readJetResidues u M p ell mon jets j i) =
        Ssc.D1.rationalResidue p (proj.eval 0) := by
      apply dataEq
      intro t ht k _
      let raw := Ssc.D1.towerCoordinate (mon.map _) ell ((polys t).coeff k) j i
      refine ⟨raw,?_,?_⟩
      · change (raw:ℚ) = (proj.comp (shift t)).coeff k
        rw [(ssc_d1_linear_substitution coord F (shift t)).symm]
        change (raw:ℚ)=coord ((F.comp ((shift t).map (algebraMap ℚ _))).coeff k)
        rw [←polyEq,Polynomial.coeff_map]
        exact (transfer.1 _ j i).symm
      · unfold Ssc.D1.readJetResidues
        rw [given t ht,Polynomial.coeff_map]
        exact ((ssc_d1_call_coordinate _ f mon ell).1 _ j i).symm
    rw [answer,endval,(ssc_d1_rational_residue p value value).1]
    exact ((ssc_d1_call_coordinate _ f mon ell).1 total j i).symm
