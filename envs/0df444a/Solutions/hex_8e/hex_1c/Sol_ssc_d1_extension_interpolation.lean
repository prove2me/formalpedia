-- Prove2me | solution 1 for ssc_d1_extension_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:06.76481+00:00
-- url     : https://prove2.me/submissions/7b479d86-e029-4dfb-9bc7-3938e34afcf5

import Definitions.hex_71.hex_ca.Def_SscExtension
import Definitions.hex_c4.hex_60.Def_SscHermite
import Theorems.hex_79.hex_c0.Thm_ssc_d1_extension_points
import Theorems.hex_07.hex_44.Thm_ssc_d1_hermite_recover


theorem solution {e : ℕ} (he : 0 < e) (p : ℕ) (f : Polynomial (Ssc.D1.Scalars p))
    (irr : Irreducible (f.map (Ssc.D1.reduction p))) (degree : (f.map (Ssc.D1.reduction p)).natDegree=e)
    {R : Type} [CommRing R] [Nontrivial R] [DecidableEq R] (φ : AdjoinRoot f →+* R)
    (samples : Finset (Fin e → Bool)) (F : Polynomial R) (values : R → R) :
    let point := fun word : Fin e → Bool => φ (AdjoinRoot.mk f (Ssc.D1.binaryPoint word))
    let nodes := samples.image point
    F.natDegree < samples.card →
    (∀ w ∈ samples, values (point w) = F.eval (point w)) →
    Ssc.D1.fromJets nodes (fun _ => 1) (fun t => Polynomial.C (values t)) = F := by
  classical
  let point := fun w : Fin e → Bool => φ (AdjoinRoot.mk f (Ssc.D1.binaryPoint w))
  let nodes := samples.image point
  dsimp only
  intro bound accurate
  have units (x y : Fin e → Bool) (ne : x ≠ y) : IsUnit (point x-point y) := by
    have mapped := (ssc_d1_extension_points he p f irr degree x y ne).map φ
    simpa [point] using mapped
  have inj : Function.Injective point := by
    intro x y eq
    by_contra ne
    exact (units x y ne).ne_zero (sub_eq_zero.mpr eq)
  apply ssc_d1_hermite_recover nodes (fun _ => 1) F (fun t => Polynomial.C (values t))
  · intro a ha b hb ne
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    exact units x y (fun eq => ne (congrArg point eq))
  · simpa [nodes,Finset.card_image_of_injective _ inj] using bound
  · intro t ht
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ht
    rw [accurate w hw]
    simpa [Ssc.D1.jetMod] using
      (dvd_neg.mpr (Polynomial.X_sub_C_dvd_sub_C_eval (p:=F) (a:=point w)))
