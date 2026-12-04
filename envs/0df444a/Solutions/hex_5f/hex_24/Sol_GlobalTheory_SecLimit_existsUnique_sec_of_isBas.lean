-- Prove2me | solution 1 for GlobalTheory.SecLimit.existsUnique_sec_of_isBas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:37:17.240171+00:00
-- url     : https://prove2.me/submissions/7cfeb45b-07f8-4b28-b37e-58c63281642a

import Mathlib
import Definitions.hex_e1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTwistedSectionOfCompatibleLevels
import Theorems.hex_14.hex_ff.Thm_GlobalTheory_SecLimit_comb_mem
import Theorems.hex_08.hex_62.Thm_GlobalTheory_SecLimit_eq_of_val
import Theorems.hex_c4.hex_af.Thm_GlobalTheory_SecLimit_existsUnique_limit
import Theorems.hex_a6.hex_53.Thm_GlobalTheory_SecLimit_pull_cst
import Theorems.hex_cc.hex_50.Thm_GlobalTheory_SecLimit_pull_mem
import Theorems.hex_01.hex_bb.Thm_GlobalTheory_SecLimit_pull_pull
import Theorems.hex_8a.hex_55.Thm_GlobalTheory_SecLimit_secVals_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
namespace GlobalTheory.SecLimit
section Twist
variable {V : Type} [CommRing V] [IsDomain V] (D : DegPre V) (k : ℕ) (α : D.X)
variable {D k α}
variable [IsLocalRing V]
set_option maxHeartbeats 1000000 in
theorem _root_.solution {X B : Scheme.{0}} {L : LB X} (hL : L.IsLB) {K : Type} [Fintype K]
    {φ : K → (B ⟶ X)} {ε : K → ℤ} {R : Type} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    {p : B ⟶ Spec (CommRingCat.of R)} {Y : ℕ → Scheme.{0}} {π : ∀ e, Y e ⟶ B}
    {q : ∀ e, Y e ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))} {θ : ∀ e, Y e ⟶ Y (e + 1)}
    (hθ : ∀ e, θ e ≫ π (e + 1) = π e) (hq : ∀ e, π e ≫ p = q e ≫ thick R I e) {m : ℕ} {b : Fin m → Vals L B}
    (hb : IsBas (cst L p) (secVals L (fun i => 𝟙 B ≫ φ i) ε) b)
    (hb' : ∀ e, IsBas (cst L (q e)) (secVals L (fun i => π e ≫ φ i) ε) (fun i => pull L (π e) (b i)))
    (f : ∀ e, LB.Sec (LB.LinComb L (fun i => π e ≫ φ i) ε))
    (hf : ∀ e z J, Good L z J → sval (f (e + 1)) (θ e) z J = sval (f e) (𝟙 _) z J) :
    ∃! s : LB.Sec (LB.LinComb L φ ε), ∀ e z J, Good L z J → sval s (π e) z J = sval (f e) (𝟙 _) z J :=
  have hmem : ∀ e, ev (f e) ∈ secVals L (fun i => π e ≫ φ i) ε := fun e => Exists.intro (f e) rfl;
  have hlim : ∃! w : Vals L B, w ∈ secVals L φ ε ∧ ∀ e, pull L (π e) w = ev (f e) :=
    GlobalTheory.SecLimit.existsUnique_limit I
      (fun e a =>
        GlobalTheory.SecLimit.pull_cst (Ideal.Quotient.mk (I ^ (e + 1)))
          (Eq.mpr
            (id
              (congrArg
                (fun _a =>
                  _a =
                    CategoryTheory.CategoryStruct.comp (q e)
                      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (e + 1))))))
                (hq e)))
            (Eq.refl (CategoryTheory.CategoryStruct.comp (q e) (ReciprocityTheory.ChartRestriction.G.Out.thick R I e))))
          a)
      (fun e w =>
        of_eq_true
          (Eq.trans
            (congrFun'
              (congrArg Eq
                (Eq.trans (GlobalTheory.SecLimit.pull_pull (π (e + 1)) (θ e) w)
                  (congrFun' (congrArg DFunLike.coe (congrArg (GlobalTheory.SecLimit.pull L) ((fun e => hθ e) e))) w)))
              ((GlobalTheory.SecLimit.pull L (π e)) w))
            (eq_self ((GlobalTheory.SecLimit.pull L (π e)) w))))
      (fun z =>
        GlobalTheory.SecLimit.comb_mem
          ((CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.appTop p)).comp
            (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of R)).inv))
          z
          (Eq.mp
              (congrFun'
                (congrArg (GlobalTheory.SecLimit.IsBas (GlobalTheory.SecLimit.cst L p))
                  (congrFun'
                    (congrArg (GlobalTheory.SecLimit.secVals L) (funext fun i => CategoryTheory.Category.id_comp (φ i)))
                    ε))
                b)
              hb).left)
      (Eq.mp
        (congrFun'
          (congrArg (GlobalTheory.SecLimit.IsBas (GlobalTheory.SecLimit.cst L p))
            (congrFun'
              (congrArg (GlobalTheory.SecLimit.secVals L) (funext fun i => CategoryTheory.Category.id_comp (φ i))) ε))
          b)
        hb)
      hb' (fun e => GlobalTheory.SecLimit.ev (f e)) hmem fun e =>
      GlobalTheory.SecLimit.secVals_ext hL
        (GlobalTheory.SecLimit.pull_mem (hmem (e + 1)) (θ e) fun j =>
          of_eq_true
            (Eq.trans
              (congrArg (Eq (CategoryTheory.CategoryStruct.comp (π e) (φ j)))
                (Eq.trans ((Category.assoc (θ e) (π (e + 1)) (φ j)).symm)
                  (congrFun' (congrArg CategoryTheory.CategoryStruct.comp ((fun e => hθ e) e)) (φ j))))
              (eq_self (CategoryTheory.CategoryStruct.comp (π e) (φ j)))))
        (hmem e) fun y J =>
        id
          (Eq.mpr
            (id
              (congrArg
                (fun _a =>
                  ReciprocityTheory.ChartRestriction.G.Geo.Tor.sval (f (e + 1)) _a y ↑J =
                    ReciprocityTheory.ChartRestriction.G.Geo.Tor.sval (f e) (CategoryTheory.CategoryStruct.id (Y e)) y
                      ↑J)
                (CategoryTheory.Category.id_comp (θ e))))
            (hf e y (↑J) J.property));
  Exists.casesOn hlim fun w h =>
    And.casesOn h fun left hwu =>
      And.casesOn left fun left hwf =>
        Exists.casesOn left fun s h =>
          Eq.ndrec (motive := fun w =>
            (∀ (y : GlobalTheory.SecLimit.Vals L B),
                (fun s =>
                      s ∈ GlobalTheory.SecLimit.secVals L φ ε ∧
                        ∀ (e : ℕ), (GlobalTheory.SecLimit.pull L (π e)) s = GlobalTheory.SecLimit.ev (f e))
                    y →
                  y = w) →
              (∀ (e : ℕ), (GlobalTheory.SecLimit.pull L (π e)) w = GlobalTheory.SecLimit.ev (f e)) →
                ∃! s,
                  ∀ (e : ℕ) (z : ↥(Y e)) (J : (Y e ⟶ X) → L.ι),
                    ReciprocityTheory.ChartRestriction.G.Geo.Tor.Good L z J →
                      ReciprocityTheory.ChartRestriction.G.Geo.Tor.sval s (π e) z J =
                        ReciprocityTheory.ChartRestriction.G.Geo.Tor.sval (f e) (CategoryTheory.CategoryStruct.id (Y e))
                          z J)
            (fun hwu hwf =>
              Exists.intro s
                ⟨fun e z J hJ =>
                  have h1 :=
                    congrFun (congrFun (congrFun (congrFun (hwf e) (Y e)) (CategoryTheory.CategoryStruct.id (Y e))) z)
                      ⟨J, hJ⟩;
                  id
                    (fun h1 =>
                      Eq.mp
                        (congrArg
                          (fun _a =>
                            ReciprocityTheory.ChartRestriction.G.Geo.Tor.sval s _a z J =
                              ReciprocityTheory.ChartRestriction.G.Geo.Tor.sval (f e)
                                (CategoryTheory.CategoryStruct.id (Y e)) z J)
                          (CategoryTheory.Category.id_comp (π e)))
                        h1)
                    h1,
                  fun s' hs' =>
                  have hev :=
                    hwu (GlobalTheory.SecLimit.ev s')
                      ⟨Exists.intro s' rfl, fun e =>
                        GlobalTheory.SecLimit.secVals_ext hL
                          (GlobalTheory.SecLimit.pull_mem (Exists.intro s' rfl) (π e) fun j => rfl) (hmem e) fun y J =>
                          id
                            (Eq.mpr
                              (id
                                (congrArg
                                  (fun _a =>
                                    ReciprocityTheory.ChartRestriction.G.Geo.Tor.sval s' _a y ↑J =
                                      ReciprocityTheory.ChartRestriction.G.Geo.Tor.sval (f e)
                                        (CategoryTheory.CategoryStruct.id (Y e)) y ↑J)
                                  (CategoryTheory.Category.id_comp (π e))))
                              (hs' e y (↑J) J.property))⟩;
                  GlobalTheory.SecLimit.eq_of_val hL fun y J =>
                    Eq.mpr
                      (id
                        (congrArg
                          (fun _a =>
                            _a B (CategoryTheory.CategoryStruct.id B) y J =
                              GlobalTheory.SecLimit.ev s B (CategoryTheory.CategoryStruct.id B) y J)
                          hev))
                      (Eq.refl (GlobalTheory.SecLimit.ev s B (CategoryTheory.CategoryStruct.id B) y J))⟩)
            h hwu hwf
end Twist
end GlobalTheory.SecLimit
end
end
