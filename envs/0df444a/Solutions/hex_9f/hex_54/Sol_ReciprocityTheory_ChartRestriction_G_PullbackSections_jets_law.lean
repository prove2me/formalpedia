-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.jets_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:31:11.603664+00:00
-- url     : https://prove2.me/submissions/28343914-223f-41e4-ab18-906f3725bb7c

import Definitions.hex_0b.hex_9d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolJetE
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_44.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnHolFamOfHolTo
import Theorems.hex_ff.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_anHolFam_of_holTo
import Theorems.hex_db.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_anSpMap_comp
import Theorems.hex_ec.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_anRen_copy
import Theorems.hex_fe.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_anRen_sum
import Theorems.hex_5e.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_anJX_jets
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_79.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isHolFam_comp
import Theorems.hex_c1.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_jetPt_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.TB.ValAt
open scoped ContDiff
attribute [local instance] Over.cartesianMonoidalCategory
variable {Y : Scheme.{0}}
variable {X : Scheme.{0}} {G : Over X} [MonObj G] {g : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (u : Sp ℂ ⟶ X) {u' : Sp ℂ ⟶ X} (ex : (Fin g → ℂ) → (Over.mk u' ⟶ G))
    (hol : IsHolFam fun z => (ex z).left) (xm : ∀ m, overAt u (Jet ℂ (Fin 1 × Fin g) m) ⟶ G)
    (hx : ∀ m, (xm m).left = jetPt (fun z => (ex z).left) hol m)
    (ex_add : ∀ z w, ex (z + w) = ex z * ex w)
    (hP : IsHolTo (Set.univ : Set (Fin (2 * g) → ℂ)) fun v =>
      pullback.lift (ex (anPr 0 v)).left (ex (anPr 1 v)).left
        ((Over.w (ex (anPr 0 v))).trans (Over.w (ex (anPr 1 v))).symm))
    (m : ℕ) :
    homAt u (jetSubstP (S := ℂ) m fun p : Fin 1 × Fin g => psTrunc m (addF ℂ g p.2)) ≫ xm m =
      (homAt u (jetCopy (S := ℂ) g m (0 : Fin 2)) ≫ xm m) * (homAt u (jetCopy (S := ℂ) g m (1 : Fin 2)) ≫ xm m) := by
  let P : (Fin (2 * g) → ℂ) → (Sp ℂ ⟶ pullback G.hom G.hom) := fun v =>
    pullback.lift (ex (anPr 0 v)).left (ex (anPr 1 v)).left
      ((Over.w (ex (anPr 0 v))).trans (Over.w (ex (anPr 1 v))).symm)
  have hPh : IsHolFam P := anHolFam_of_holTo hP
  have hPf : ∀ v, P v ≫ pullback.fst G.hom G.hom = (ex (anPr 0 v)).left := fun v => pullback.lift_fst _ _ _
  have hPs : ∀ v, P v ≫ pullback.snd G.hom G.hom = (ex (anPr 1 v)).left := fun v => pullback.lift_snd _ _ _
  have hPm : ∀ v, P v ≫ (MonObj.mul : G ⊗ G ⟶ G).left = (ex (anSum v)).left := by
    intro v
    have h1 : ex (anSum v) = ex (anPr 0 v) * ex (anPr 1 v) := by rw [← ex_add]; rfl
    rw [h1, CategoryTheory.Hom.mul_def, Over.comp_left, Over.lift_left]
  have hol0 : IsHolFam fun v => (ex (anPr 0 v)).left := by
    have h := isHolFam_comp P hPh (pullback.fst G.hom G.hom)
    rwa [show (fun v => P v ≫ pullback.fst G.hom G.hom) = fun v => (ex (anPr 0 v)).left from funext hPf] at h
  have hol1 : IsHolFam fun v => (ex (anPr 1 v)).left := by
    have h := isHolFam_comp P hPh (pullback.snd G.hom G.hom)
    rwa [show (fun v => P v ≫ pullback.snd G.hom G.hom) = fun v => (ex (anPr 1 v)).left from funext hPs] at h
  have hols : IsHolFam fun v => (ex (anSum v)).left := by
    have h := isHolFam_comp P hPh (MonObj.mul : G ⊗ G ⟶ G).left
    rwa [show (fun v => P v ≫ (MonObj.mul : G ⊗ G ⟶ G).left) = fun v => (ex (anSum v)).left from funext hPm] at h
  have Jc : ∀ (i : Fin 2) (hA : IsHolFam fun v => (ex (anPr i v)).left),
      (homAt u (jetCopy (S := ℂ) g m i) ≫ xm m).left =
        spMap ((anRen m : Jet ℂ (Fin 1 × Fin (2 * g)) m →ₐ[ℂ] Jet ℂ (Fin 2 × Fin g) m) :
          Jet ℂ (Fin 1 × Fin (2 * g)) m →+* Jet ℂ (Fin 2 × Fin g) m) ≫ jetPt (fun v => (ex (anPr i v)).left) hA m := by
    intro i hA
    have hring : ((jetCopy (S := ℂ) g m i : Jet ℂ (Fin 1 × Fin g) m →ₐ[ℂ] Jet ℂ (Fin 2 × Fin g) m) :
        Jet ℂ (Fin 1 × Fin g) m →+* Jet ℂ (Fin 2 × Fin g) m) =
        ((anRen m : Jet ℂ (Fin 1 × Fin (2 * g)) m →ₐ[ℂ] Jet ℂ (Fin 2 × Fin g) m) :
          Jet ℂ (Fin 1 × Fin (2 * g)) m →+* Jet ℂ (Fin 2 × Fin g) m).comp
          ((jetMap (anLin (anPr i)) (anLin_mem _) : Jet ℂ (Fin 1 × Fin g) m →ₐ[ℂ] Jet ℂ (Fin 1 × Fin (2 * g)) m) :
            Jet ℂ (Fin 1 × Fin g) m →+* Jet ℂ (Fin 1 × Fin (2 * g)) m) :=
      RingHom.ext fun a => (anRen_copy m i a).symm
    rw [Over.comp_left, hx]
    show spMap _ ≫ jetPt _ hol m = _
    rw [hring, anSpMap_comp, Category.assoc, anJX_jets ex hol m (anPr i) hA]
  have Js : (homAt u (jetSubstP (S := ℂ) m fun p : Fin 1 × Fin g => psTrunc m (addF ℂ g p.2)) ≫ xm m).left =
      spMap ((anRen m : Jet ℂ (Fin 1 × Fin (2 * g)) m →ₐ[ℂ] Jet ℂ (Fin 2 × Fin g) m) :
        Jet ℂ (Fin 1 × Fin (2 * g)) m →+* Jet ℂ (Fin 2 × Fin g) m) ≫ jetPt (fun v => (ex (anSum v)).left) hols m := by
    have hring : ((jetSubstP (S := ℂ) m fun p : Fin 1 × Fin g => psTrunc m (addF ℂ g p.2) :
        Jet ℂ (Fin 1 × Fin g) m →ₐ[ℂ] Jet ℂ (Fin 2 × Fin g) m) : Jet ℂ (Fin 1 × Fin g) m →+* Jet ℂ (Fin 2 × Fin g) m) =
        ((anRen m : Jet ℂ (Fin 1 × Fin (2 * g)) m →ₐ[ℂ] Jet ℂ (Fin 2 × Fin g) m) :
          Jet ℂ (Fin 1 × Fin (2 * g)) m →+* Jet ℂ (Fin 2 × Fin g) m).comp
          ((jetMap (anLin anSum) (anLin_mem _) : Jet ℂ (Fin 1 × Fin g) m →ₐ[ℂ] Jet ℂ (Fin 1 × Fin (2 * g)) m) :
            Jet ℂ (Fin 1 × Fin g) m →+* Jet ℂ (Fin 1 × Fin (2 * g)) m) :=
      RingHom.ext fun a => (anRen_sum m a).symm
    rw [Over.comp_left, hx]
    show spMap _ ≫ jetPt _ hol m = _
    rw [hring, anSpMap_comp, Category.assoc, anJX_jets ex hol m anSum hols]
  apply Over.OverMorphism.ext
  rw [Js, CategoryTheory.Hom.mul_def, Over.comp_left, Over.lift_left]
  have hl : pullback.lift (homAt u (jetCopy (S := ℂ) g m (0 : Fin 2)) ≫ xm m).left
      (homAt u (jetCopy (S := ℂ) g m (1 : Fin 2)) ≫ xm m).left (by rw [Over.w, Over.w]) =
      spMap ((anRen m : Jet ℂ (Fin 1 × Fin (2 * g)) m →ₐ[ℂ] Jet ℂ (Fin 2 × Fin g) m) :
        Jet ℂ (Fin 1 × Fin (2 * g)) m →+* Jet ℂ (Fin 2 × Fin g) m) ≫ jetPt P hPh m := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, jetPt_comp P hPh _ _ hol0 hPf, Jc 0 hol0]
    · rw [pullback.lift_snd, Category.assoc, jetPt_comp P hPh _ _ hol1 hPs, Jc 1 hol1]
  rw [hl, Category.assoc, jetPt_comp P hPh _ _ hols hPm]
end ReciprocityTheory.ChartRestriction.G.PullbackSections
