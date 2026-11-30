-- Prove2me | solution 1 for UpperTheory.V.CA.universalDeformationRing_localCharacters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:55:45.515041+00:00
-- url     : https://prove2.me/submissions/89103ebd-3e56-4339-8715-c1da4d84649d

import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_99.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivLift
import Definitions.hex_a6.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivCond
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_52.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfKernel
import Definitions.hex_77.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UniversalDeformationRingLocalCharacters
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_93.hex_38.Thm_UpperTheory_Reformulated_B_LocallyConstantOfKernel_lc_of_ker
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_4e.hex_4b.Thm_UpperTheory_V_Alg_co_res
import Theorems.hex_3a.hex_23.Thm_UpperTheory_V_Alg_univ_cond
import Theorems.hex_17.hex_3f.Thm_UpperTheory_V_Alg_univ_lift
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
private theorem lc_of_open {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
    (f : G →* H) (h : IsOpen (f.ker : Set G)) : IsLocallyConstant f :=
  _root_.UpperTheory.Reformulated.B.LocallyConstantOfKernel.lc_of_ker f h
private theorem eq_one_of_pow {k : Type} [Field k] (l : ℕ) [Fact l.Prime] [CharP k l] (x : k) (m : ℕ)
    (h : x ^ l ^ m = 1) : x = 1 := by
  have h2 : (x - 1) ^ l ^ m = 0 := by rw [sub_pow_char_pow, h]; simp
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero m (Fact.out : l.Prime).ne_zero) |>.1 h2)
private theorem psib_th {l : ℕ} [Fact l.Prime] {F : GFrame l} {O : Type} [CommRing O] [IsLocalRing O]
    [CharP (ResidueField O) l] [Algebra ℤ_[l] O] {n : ℕ} (r : Resid F O n) (v : F.Vl) (i : Fin n) (g : F.mu v) :
    ((r.psib v i g : (ResidueField O)ˣ) : ResidueField O) = residue O (r.th v i g) := by
  obtain ⟨m, hm⟩ := (CommGroup.primaryComponent.isPGroup (G := TopologicalAbelianization (F.Gv v)) (p := l))
    ⟨QuotientGroup.mk' _ (g : F.Gv v), g.2⟩
  have h1 : (QuotientGroup.mk' (commutator (F.Gv v)).topologicalClosure ((g : F.Gv v) ^ l ^ m)) = 1 := by
    rw [map_pow]; exact congrArg Subtype.val hm
  have h2 : (g : F.Gv v) ^ l ^ m ∈ (commutator (F.Gv v)).topologicalClosure := (QuotientGroup.eq_one_iff _).1 h1
  have h3 : (commutator (F.Gv v)).topologicalClosure ≤ (r.psib v i).ker :=
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker _)
      (Subgroup.isClosed_of_isOpen _ (r.psib_open v i))
  have h4 : r.psib v i g ^ l ^ m = 1 := by rw [← map_pow]; exact h3 h2
  have h5 : r.th v i g ^ l ^ m = 1 := by rw [← map_pow]; exact r.th_comm v i _ h2
  rw [eq_one_of_pow l ((r.psib v i g : (ResidueField O)ˣ) : ResidueField O) m
      (by rw [← Units.val_pow_eq_pow_val, h4, Units.val_one]),
    eq_one_of_pow l (residue O (r.th v i g)) m
      (by rw [← map_pow, ← Units.val_pow_eq_pow_val, h5, Units.val_one, map_one])]
end

set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
namespace UpperTheory.V.CA
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {F : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharP (ResidueField O) l] [Algebra ℤ_[l] O] {n : ℕ} (r : Resid F O n) (v : F.Vl) (i : Fin n), PhiCond (F.Gv v) l → ∃ (R : Type) (_ : CommRing R) (_ : Algebra O R) (_ : IsCO O R) (ψ : F.Gv v →* Rˣ), r.IsPsi v i ψ ∧ ∀ (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'] (ψ' : F.Gv v →* R'ˣ), r.IsPsi v i ψ' → ∃! f : R →ₐ[O] R', pushCh (f : R →+* R') ψ = ψ' := by
  intro l _ F O _ _ _ _ _ _ _ n r v i hΦ
  have hlc : IsLocallyConstant (r.psib v i) := lc_of_open _ (r.psib_open v i)
  have hlc' : IsLocallyConstant (toMat (r.psib v i)) :=
    hlc.comp fun x => (Matrix.of fun _ _ => (x : ResidueField O) : Matrix Unit Unit (ResidueField O))
  obtain ⟨R₀, _, _, _, u, hu⟩ := univ_lift l O (F.Gv v) Unit (toMat (r.psib v i)) hΦ hlc'
  let P : Cond O (toMat (r.psib v i)) := fun R _ _ _ s =>
    ∀ g : F.mu v, s.hom g () () = algebraMap O R (r.th v i g)
  have hP : P.IsClosed := fun R _ _ _ s => by
    refine ⟨Ideal.span (Set.range fun g : F.mu v => s.hom g () () - algebraMap O R (r.th v i g)),
      fun R' _ _ _ f => ⟨fun h x hx => ?_, fun h g => ?_⟩⟩
    · have : Ideal.span (Set.range fun g : F.mu v => s.hom g () () - algebraMap O R (r.th v i g)) ≤
          RingHom.ker f := by
        rw [Ideal.span_le]
        rintro _ ⟨g, rfl⟩
        show f _ = 0
        rw [map_sub, AlgHom.commutes, sub_eq_zero]
        exact h g
      exact this hx
    · have := h _ (Ideal.subset_span ⟨g, rfl⟩)
      rwa [map_sub, AlgHom.commutes, sub_eq_zero] at this
  haveI := (co_res O).1
  have hres : ∀ x : ResidueField O, res O (ResidueField O) x = x := fun x => by
    obtain ⟨a, rfl⟩ := residue_surjective x
    exact (res O (ResidueField O)).commutes a
  let r₁ : Lift O (toMat (r.psib v i)) (ResidueField O) :=
    { hom := toMat (r.psib v i)
      cont := fun a b N => hlc.comp fun x => Ideal.Quotient.mk _ (x : ResidueField O)
      red := fun g a b => hres _ }
  obtain ⟨R, _, _, _, p, -, hR⟩ := univ_cond O (F.Gv v) Unit _ R₀ u _ P hu hP
    ⟨ResidueField O, inferInstance, inferInstance, inferInstance, r₁, trivial, fun g => psib_th r v i g⟩
  refine ⟨R, inferInstance, inferInstance, inferInstance, ofMat (u.map p).hom,
    ⟨(u.map p).cont () (), fun g => (u.map p).red g () (), ((hR R).1 (AlgHom.id O R)).2⟩, fun R' _ _ _ ψ' h' => ?_⟩
  let s : Lift O (toMat (r.psib v i)) R' :=
    { hom := toMat ψ'
      cont := fun a b => h'.cont
      red := fun g a b => h'.red g }
  obtain ⟨f, hf, huniq⟩ := (hR R').2 s ⟨trivial, h'.mu⟩
  refine ⟨f, ?_, fun f' hf' => huniq f' ?_⟩
  · ext g
    exact congrArg (fun t : Lift O (toMat (r.psib v i)) R' => t.hom g () ()) hf
  · ext g a b
    exact congrArg (fun t : F.Gv v →* R'ˣ => ((t g : R'ˣ) : R')) hf'
end UpperTheory.V.CA
