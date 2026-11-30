-- Prove2me | solution 1 for EquivariantHomogeneous.equivariant_maps_iso_double_coset_kernels
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:19:39.721036+00:00
-- url     : https://prove2.me/submissions/59f2bce0-8974-4e37-a8ae-cf67b503ceaf

import Mathlib
import Definitions.hex_a1.hex_94.Def_EquivariantHomogeneous_Basic

open EquivariantHomogeneous

namespace EquivariantHomogeneous

theorem _root_.solution {G : Type*} [Group G] [Fintype G] {H₁ H₂ : Subgroup G}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
    (s₁ : CosetSection H₁) (γ : DoubleCosetSection H₂ H₁)
    (ρ₁ : Representation ℝ H₁ V₁) (ρ₂ : Representation ℝ H₂ V₂) :
    (∀ (x : DoubleCoset.Quotient (H₂ : Set G) (H₁ : Set G)) (h k : H₂),
      (h : G) • (QuotientGroup.mk (γ.toFun x) : G ⧸ H₁) = QuotientGroup.mk (γ.toFun x) →
      (k : G) • (QuotientGroup.mk (γ.toFun x) : G ⧸ H₁) = QuotientGroup.mk (γ.toFun x) →
      rhoStab s₁ γ ρ₁ x ((h : G) * k) = (rhoStab s₁ γ ρ₁ x h).comp (rhoStab s₁ γ ρ₁ x k)) ∧
    (∀ x : DoubleCoset.Quotient (H₂ : Set G) (H₁ : Set G), rhoStab s₁ γ ρ₁ x 1 = LinearMap.id) ∧
    (∀ κ ∈ kernelsD s₁ γ ρ₁ ρ₂,
      (∀ f ∈ mackey ρ₁, corr (liftKernel s₁ ρ₁ (extendKernel s₁ γ ρ₁ ρ₂ κ)) f ∈ mackey ρ₂) ∧
      ∀ (u : G) (f : G → V₁), f ∈ mackey ρ₁ →
        corr (liftKernel s₁ ρ₁ (extendKernel s₁ γ ρ₁ ρ₂ κ)) (indG u f) =
          indG u (corr (liftKernel s₁ ρ₁ (extendKernel s₁ γ ρ₁ ρ₂ κ)) f)) ∧
    ∀ Φ ∈ equivariantMaps ρ₁ ρ₂,
      ∃! κ : DoubleCoset.Quotient (H₂ : Set G) (H₁ : Set G) → V₁ →ₗ[ℝ] V₂,
        κ ∈ kernelsD s₁ γ ρ₁ ρ₂ ∧
        ∀ f : mackey ρ₁, ((Φ f : mackey ρ₂) : G → V₂) =
          corr (liftKernel s₁ ρ₁ (extendKernel s₁ γ ρ₁ ρ₂ κ)) (f : G → V₁) := by
  classical
  have cosetIso :
    (∀ κ ∈ kernelsC s₁ ρ₁ ρ₂,
      (∀ f ∈ mackey ρ₁, corr (liftKernel s₁ ρ₁ κ) f ∈ mackey ρ₂) ∧
      ∀ (u : G) (f : G → V₁), f ∈ mackey ρ₁ →
        corr (liftKernel s₁ ρ₁ κ) (indG u f) = indG u (corr (liftKernel s₁ ρ₁ κ) f)) ∧
    ∀ Φ ∈ equivariantMaps ρ₁ ρ₂, ∃! κ : G ⧸ H₁ → V₁ →ₗ[ℝ] V₂, κ ∈ kernelsC s₁ ρ₁ ρ₂ ∧
      ∀ f : mackey ρ₁, ((Φ f : mackey ρ₂) : G → V₂) = corr (liftKernel s₁ ρ₁ κ) (f : G → V₁) := by
    classical
    have groupIso :
      (∀ κ ∈ kernelsG ρ₁ ρ₂,
        (∀ f ∈ mackey ρ₁, corr κ f ∈ mackey ρ₂) ∧
        ∀ (u : G) (f : G → V₁), f ∈ mackey ρ₁ → corr κ (indG u f) = indG u (corr κ f)) ∧
      ∀ Φ ∈ equivariantMaps ρ₁ ρ₂, ∃! κ : G → V₁ →ₗ[ℝ] V₂, κ ∈ kernelsG ρ₁ ρ₂ ∧
        ∀ f : mackey ρ₁, ((Φ f : mackey ρ₂) : G → V₂) = corr κ (f : G → V₁) := by
      classical
      have commute (J : G → V₁ →ₗ[ℝ] V₂) (u : G) (f : G → V₁) :
          corr J (indG u f) = indG u (corr J f) := by
        funext g
        simpa [corr, indG, mul_assoc] using
          (Equiv.sum_comp (Equiv.mulLeft u) (fun t : G => J (g⁻¹*t) (f (u⁻¹*t)))).symm
      constructor
      · intro J hJ
        refine ⟨?_,fun u f _ => commute J u f⟩
        intro f _ g h
        change (∑ t, J ((g*(h:G))⁻¹*t) (f t)) = ρ₂ h⁻¹ (∑ t, J (g⁻¹*t) (f t))
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro t _
        simpa [mul_assoc,Module.End.one_eq_id] using LinearMap.congr_fun (hJ (g⁻¹*t) 1 h⁻¹) (f t)
      intro Φ hΦ
      let D (g : G) (v : V₁) (t : G) := ∑ h : H₁, if t = g*(h:G) then ρ₁ h⁻¹ v else 0
      have dm (g : G) (v : V₁) : D g v ∈ mackey ρ₁ := by
        intro t k
        change (∑ h : H₁, if t*(k:G) = g*(h:G) then ρ₁ h⁻¹ v else 0) = ρ₁ k⁻¹ (D g v t)
        unfold D
        rw [map_sum]
        conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight k)]
        apply Finset.sum_congr rfl
        intro h _
        by_cases eq : t = g*(h:G) <;> simp [eq,← mul_assoc,apply_ite,Module.End.mul_apply]
      let B (g : G) : V₁ →ₗ[ℝ] mackey ρ₁ :=
        { toFun := fun v => ⟨D g v, dm g v⟩
          map_add' := by
            intro v w
            apply Subtype.ext
            funext t
            change D g (v+w) t = D g v t + D g w t
            unfold D
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro h _
            split <;> simp_all
          map_smul' := by
            intro c v
            apply Subtype.ext
            funext t
            change D g (c • v) t = c • D g v t
            simp [D,Finset.smul_sum,smul_ite] }
      let E : mackey ρ₂ →ₗ[ℝ] V₂ := (LinearMap.proj (1:G)).comp (mackey ρ₂).subtype
      let n : ℝ := Fintype.card H₁
      have hn : n ≠ 0 := by dsimp [n]; positivity
      let K (g : G) := n⁻¹ • (E.comp (Φ.comp (B g)))
      have bleft (u g : G) (v : V₁) :
          (B (u*g) v : G → V₁) = indG u (B g v : G → V₁) := by
        funext t
        simp [B,D,indG,mul_assoc,inv_mul_eq_iff_eq_mul]
      have bright (g : G) (k : H₁) (v : V₁) : B (g*k) v = B g (ρ₁ k v) := by
        apply Subtype.ext
        funext t
        change D (g*k) v t = D g (ρ₁ k v) t
        unfold D
        conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft k)]
        apply Finset.sum_congr rfl
        intro h _
        simp [mul_assoc,← Module.End.mul_apply,← map_mul]
      have evalK (g : G) (v : V₁) : K g v = n⁻¹ • ((Φ (B g v) : mackey ρ₂) : G → V₂) 1 := rfl
      have kg : K ∈ kernelsG ρ₁ ρ₂ := by
        intro g k h
        ext v
        simp only [LinearMap.comp_apply,evalK,bright]
        have eq := congrFun (hΦ (h:G) _ _ (bleft h g (ρ₁ k v))) 1
        simp only [indG,mul_one] at eq
        rw [eq]
        have m := (Φ (B g (ρ₁ k v))).property 1 h⁻¹
        simpa using congrArg (n⁻¹ • ·) m
      have decomp (f : mackey ρ₁) : (∑ g, B g ((f : G → V₁) g)) = n • f := by
        apply Subtype.ext
        funext t
        simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply]
        change (∑ g, ∑ h : H₁, if t = g*(h:G) then ρ₁ h⁻¹ ((f : G → V₁) g) else 0) = _
        rw [Finset.sum_comm]
        have cond (g : G) (h : H₁) : t = g*(h:G) ↔ g = t*(h:G)⁻¹ := by rw [eq_mul_inv_iff_mul_eq]; exact eq_comm
        simp_rw [cond]
        have term (h : H₁) : ρ₁ h⁻¹ ((f : G → V₁) (t*(h:G)⁻¹)) = (f : G → V₁) t := by
          simpa using (f.property (t*(h:G)⁻¹) h).symm
        simp [term,n,Nat.cast_smul_eq_nsmul]
      have atOne (f : mackey ρ₁) : ((Φ f : mackey ρ₂) : G → V₂) 1 = corr K (f : G → V₁) 1 := by
        change E (Φ f) = _
        simp only [corr, inv_one,one_mul,evalK,← Finset.smul_sum]
        change _ = n⁻¹ • ∑ g, (E.comp Φ) (B g ((f : G → V₁) g))
        rw [← map_sum,decomp,map_smul,inv_smul_smul₀ hn]
        rfl
      refine ⟨K,⟨kg,?_⟩,?_⟩
      · intro f
        funext g
        let q : mackey ρ₁ := ⟨indG g⁻¹ (f : G → V₁),by
          intro t h
          simpa [indG,mul_assoc] using f.property (g*t) h⟩
        have eq := congrFun (hΦ g⁻¹ f q rfl) 1
        have ec := congrFun (commute K g⁻¹ (f : G → V₁)) 1
        simpa [indG] using eq.symm.trans ((atOne q).trans ec)
      · rintro J ⟨hj,hrep⟩
        funext g
        ext v
        have eq := congrFun (hrep (B g v)) 1
        have recover : corr J (B g v : G → V₁) 1 = n • J g v := by
          change (∑ t, J (1⁻¹*t) (D g v t)) = _
          simp only [inv_one,one_mul,D,map_sum]
          rw [Finset.sum_comm]
          simp only [apply_ite,map_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
          have term (h : H₁) : J (g*h) (ρ₁ h⁻¹ v) = J g v := by
            have hh := LinearMap.congr_fun (hj g h 1) (ρ₁ h⁻¹ v)
            simpa [← Module.End.mul_apply,← map_mul] using hh
          simp [term,n,Nat.cast_smul_eq_nsmul]
        rw [evalK,eq,recover,inv_smul_smul₀ hn]
    have lifts :
      (∀ (κ : G ⧸ H₁ → V₁ →ₗ[ℝ] V₂) (g : G) (h₁ : H₁),
        liftKernel s₁ ρ₁ κ (g * (h₁ : G)) = (liftKernel s₁ ρ₁ κ g).comp (ρ₁ h₁)) ∧
      (∀ κ : G ⧸ H₁ → V₁ →ₗ[ℝ] V₂,
        (∀ (g : G) (h₂ : H₂),
          liftKernel s₁ ρ₁ κ ((h₂ : G) * g) = (ρ₂ h₂).comp (liftKernel s₁ ρ₁ κ g)) ↔
        κ ∈ kernelsC s₁ ρ₁ ρ₂) ∧
      (∀ κ ∈ kernelsC s₁ ρ₁ ρ₂, liftKernel s₁ ρ₁ κ ∈ kernelsG ρ₁ ρ₂) ∧
      (∀ κ ∈ kernelsG ρ₁ ρ₂, (fun x => κ (s₁.toFun x)) ∈ kernelsC s₁ ρ₁ ρ₂) ∧
      (∀ κ ∈ kernelsC s₁ ρ₁ ρ₂, (fun x => liftKernel s₁ ρ₁ κ (s₁.toFun x)) = κ) ∧
      (∀ κ ∈ kernelsG ρ₁ ρ₂, liftKernel s₁ ρ₁ (fun x => κ (s₁.toFun x)) = κ) := by
      classical
      let e : G ⧸ H₁ := QuotientGroup.mk (1 : G)
      have he (g : G) : (hElem s₁ g : G) = (s₁.toFun (QuotientGroup.mk g))⁻¹ * g := by
        change (s₁.toFun (QuotientGroup.mk (g*1)))⁻¹ * g * s₁.toFun (QuotientGroup.mk 1) = _
        rw [mul_one, s₁.toFun_one, mul_one]
      have rep (x : G ⧸ H₁) : hElem s₁ (s₁.toFun x) = 1 := by
        apply Subtype.ext
        change (hElem s₁ (s₁.toFun x) : G) = 1
        rw [he, s₁.mk_toFun, inv_mul_cancel]
      have dec (g : G) : s₁.toFun (QuotientGroup.mk g) * (hElem s₁ g : G) = g := by rw [he, mul_inv_cancel_left]
      have hr (g : G) (h : H₁) : hElem s₁ (g * h) = hElem s₁ g * h := by
        apply Subtype.ext
        change (hElem s₁ (g * (h : G)) : G) = (hElem s₁ g : G) * h
        rw [he, he, QuotientGroup.mk_mul_of_mem g h.property, mul_assoc]
      have hp (a b : G) : hElem s₁ (a*b) = hfun s₁ (QuotientGroup.mk b) a * hElem s₁ b := by
        apply Subtype.ext
        change (hElem s₁ (a*b) : G) = ((s₁.toFun (QuotientGroup.mk (a*b)))⁻¹*a*s₁.toFun (QuotientGroup.mk b))*(hElem s₁ b : G)
        rw [he, he]
        group
      have evalRep (κ : G ⧸ H₁ → V₁ →ₗ[ℝ] V₂) (x : G ⧸ H₁) :
          liftKernel s₁ ρ₁ κ (s₁.toFun x) = κ x := by simp [liftKernel,s₁.mk_toFun,rep,Module.End.one_eq_id]
      have right (κ : G ⧸ H₁ → V₁ →ₗ[ℝ] V₂) (g : G) (h : H₁) :
          liftKernel s₁ ρ₁ κ (g*h) = (liftKernel s₁ ρ₁ κ g).comp (ρ₁ h) := by
        ext v
        simp [liftKernel,hr,QuotientGroup.mk_mul_of_mem g h.property,Module.End.mul_apply]
      have iffLeft (κ : G ⧸ H₁ → V₁ →ₗ[ℝ] V₂) :
          (∀ (g : G) (h : H₂), liftKernel s₁ ρ₁ κ (h*g) = (ρ₂ h).comp (liftKernel s₁ ρ₁ κ g)) ↔
            κ ∈ kernelsC s₁ ρ₁ ρ₂ := by
        constructor
        · intro L h x
          let k := hfun s₁ x (h:G)
          have proj : (QuotientGroup.mk ((h:G)*s₁.toFun x) : G ⧸ H₁) = (h:G) • x := by
            change (h:G) • (QuotientGroup.mk (s₁.toFun x) : G ⧸ H₁) = _
            rw [s₁.mk_toFun]
          have hc : hElem s₁ ((h:G)*s₁.toFun x) = k := by rw [hp, s₁.mk_toFun, rep, mul_one]
          have E := L (s₁.toFun x) h
          rw [evalRep] at E
          ext v
          have point := LinearMap.congr_fun E ((ρ₁ k⁻¹) v)
          simpa [liftKernel, proj, hc, ← Module.End.mul_apply, ← map_mul, k] using point
        · intro K g h
          change ∀ (h : H₂) (x : G ⧸ H₁), _ at K
          ext v
          change κ ((h:G) • (QuotientGroup.mk g : G ⧸ H₁)) (ρ₁ (hElem s₁ ((h:G)*g)) v) = _
          rw [K, hp, map_mul]
          simp only [liftKernel, LinearMap.comp_apply, Module.End.mul_apply]
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      have recG (κ : G → V₁ →ₗ[ℝ] V₂) (K : κ ∈ kernelsG ρ₁ ρ₂) (g : G) :
          liftKernel s₁ ρ₁ (fun x => κ (s₁.toFun x)) g = κ g := by
        have E := K (s₁.toFun (QuotientGroup.mk g)) (hElem s₁ g) 1
        simpa [liftKernel,dec,Module.End.one_eq_id] using E.symm
      refine ⟨right,iffLeft,?_,?_,fun κ _ => funext (evalRep κ),fun κ K => funext (recG κ K)⟩
      · intro κ K g h₁ h₂
        rw [right,(iffLeft κ).mpr K]
        rfl
      · intro κ K
        apply (iffLeft _).mp
        intro g h
        rw [recG κ K, recG κ K]
        simpa [Module.End.one_eq_id] using K g 1 h
    obtain ⟨valid,repr⟩ := groupIso
    obtain ⟨up,down,du,ud⟩ := lifts.2.2
    constructor
    · intro κ K
      exact valid _ (up κ K)
    · intro Φ hΦ
      obtain ⟨J,⟨hJ,rep⟩,unique⟩ := repr Φ hΦ
      refine ⟨fun x => J (s₁.toFun x),⟨down J hJ,?_⟩,?_⟩
      · simpa only [ud J hJ] using rep
      · rintro κ ⟨K,eq⟩
        have id := unique (liftKernel s₁ ρ₁ κ) ⟨up κ K,eq⟩
        rw [← id,du κ K]
  have doubleIso :
    (∀ κ ∈ kernelsC s₁ ρ₁ ρ₂, restrictKernel γ κ ∈ kernelsD s₁ γ ρ₁ ρ₂) ∧
    (∀ κ ∈ kernelsD s₁ γ ρ₁ ρ₂, extendKernel s₁ γ ρ₁ ρ₂ κ ∈ kernelsC s₁ ρ₁ ρ₂) ∧
    (∀ κ ∈ kernelsC s₁ ρ₁ ρ₂, extendKernel s₁ γ ρ₁ ρ₂ (restrictKernel γ κ) = κ) ∧
    (∀ κ ∈ kernelsD s₁ γ ρ₁ ρ₂, restrictKernel γ (extendKernel s₁ γ ρ₁ ρ₂ κ) = κ) := by
    classical
    let p (x : DoubleCoset.Quotient (H₂ : Set G) (H₁ : Set G)) : G ⧸ H₁ := QuotientGroup.mk (γ.toFun x)
    let d := dcOf H₂ H₁
    have dm (g : G) : d (QuotientGroup.mk g) = DoubleCoset.mk H₂ H₁ g := by
      let y : G ⧸ H₁ := QuotientGroup.mk g
      have out : (QuotientGroup.mk y.out : G ⧸ H₁) = QuotientGroup.mk g := Quotient.out_eq y
      have mem := QuotientGroup.eq.mp out
      exact (DoubleCoset.eq H₂ H₁ _ _).mpr ⟨1,H₂.one_mem,_,mem,by simp [y]⟩
    have dp (x) : d (p x) = x := (dm _).trans (γ.mk_toFun x)
    have di (h : H₂) (y : G ⧸ H₁) : d ((h:G) • y) = d y := by
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
      change d (QuotientGroup.mk ((h:G)*g)) = _
      rw [dm,dm]
      exact ((DoubleCoset.eq H₂ H₁ _ _).mpr ⟨h,h.property,1,H₁.one_mem,by simp⟩).symm
    let sel (y : G ⧸ H₁) := Classical.epsilon fun h : H₂ => y = (h:G) • p (d y)
    have hs (y : G ⧸ H₁) : y = (sel y : G) • p (d y) := by
      refine Classical.epsilon_spec (p := fun h : H₂ => y = (h:G) • p (d y)) ?_
      obtain ⟨h,hh,k,hk,eq⟩ := (DoubleCoset.eq H₂ H₁ _ _).mp (γ.mk_toFun (d y) :
        DoubleCoset.mk H₂ H₁ (γ.toFun (d y)) = DoubleCoset.mk H₂ H₁ y.out)
      refine ⟨⟨h,hh⟩,?_⟩
      calc
        y = QuotientGroup.mk y.out := (Quotient.out_eq y).symm
        _ = QuotientGroup.mk (h * γ.toFun (d y)) := by rw [eq,QuotientGroup.mk_mul_of_mem _ hk]
        _ = _ := rfl
    let T (h : H₂) (y : G ⧸ H₁) (A : V₁ →ₗ[ℝ] V₂) := (ρ₂ h).comp (A.comp (ρ₁ (hfun s₁ y h)⁻¹))
    have coc (h k : H₂) (y : G ⧸ H₁) : hfun s₁ y ((h:G)*k) =
        hfun s₁ ((k:G) • y) h * hfun s₁ y k := by
      apply Subtype.ext
      simp [hfun,mul_smul,mul_assoc]
    have compT (h k : H₂) y A : T (h*k) y A = T h ((k:G) • y) (T k y A) := by
      ext v
      simp [T,coc,Module.End.mul_apply]
    have same (κ) (K : κ ∈ kernelsD s₁ γ ρ₁ ρ₂) (x) (h k : H₂)
        (eq : (h:G) • p x = (k:G) • p x) : T h (p x) (κ x) = T k (p x) (κ x) := by
      let l := k⁻¹*h
      have fix : (l:G) • p x = p x := by simp [l,mul_smul,eq]
      have m : κ x = T l (p x) (κ x) := K x l fix
      calc
        T h (p x) (κ x) = T (k*l) (p x) (κ x) := by simp [l]
        _ = _ := by rw [compT,fix,← m]
    have ex (κ) (y) : extendKernel s₁ γ ρ₁ ρ₂ κ y = T (sel y) (p (d y)) (κ (d y)) := rfl
    refine ⟨?_,?_,?_,?_⟩
    · intro κ K x h fix
      simpa only [restrictKernel,fix] using K h (QuotientGroup.mk (γ.toFun x))
    · intro κ K h y
      let z := (h:G) • y
      have dz : d z = d y := di h y
      have hz : (sel z : G) • p (d y) = ((h*sel y : H₂):G) • p (d y) := by
        rw [← dz,← hs z,dz]
        change (h:G) • y = ((h:G)*(sel y:G)) • p (d y)
        rw [mul_smul,← hs y]
      change extendKernel _ _ _ _ κ z = T h y (extendKernel _ _ _ _ κ y)
      rw [ex,ex,dz,same κ K _ _ _ hz,compT,← hs y]
    · intro κ K
      funext y
      rw [ex]
      exact (K (sel y) (p (d y))).symm.trans (congrArg κ (hs y).symm)
    · intro κ K
      funext x
      change extendKernel _ _ _ _ κ (p x) = κ x
      rw [ex,dp]
      have fix := (hs (p x)).symm
      rw [dp] at fix
      exact (K x _ fix).symm
  refine ⟨?_,?_,?_⟩
  · intro x h k _ hk
    unfold rhoStab
    have coc : hfun s₁ (QuotientGroup.mk (γ.toFun x)) ((h:G)*k) =
        hfun s₁ (QuotientGroup.mk (γ.toFun x)) h * hfun s₁ (QuotientGroup.mk (γ.toFun x)) k := by
      apply Subtype.ext
      simp [hfun,mul_smul,hk,mul_assoc]
    rw [coc,map_mul] <;> rfl
  · intro x
    have id : hfun s₁ (QuotientGroup.mk (γ.toFun x)) 1 = 1 := by
      apply Subtype.ext
      simp [hfun]
    simp [rhoStab,id,Module.End.one_eq_id]
  · obtain ⟨down,up,ud,du⟩ := doubleIso
    obtain ⟨valid,repr⟩ := cosetIso
    constructor
    · intro κ K
      exact valid _ (up κ K)
    · intro Φ hΦ
      obtain ⟨J,⟨hJ,rep⟩,unique⟩ := repr Φ hΦ
      refine ⟨restrictKernel γ J,⟨down J hJ,?_⟩,?_⟩
      · simpa only [ud J hJ] using rep
      · rintro κ ⟨K,eq⟩
        have id := unique (extendKernel s₁ γ ρ₁ ρ₂ κ) ⟨up κ K,eq⟩
        rw [← id,du κ K]

end EquivariantHomogeneous
