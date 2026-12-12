-- Prove2me | solution 1 for TransducerLCU.mixSharedBranches
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-12T19:15:36.550664+00:00
-- url     : https://prove2.me/submissions/0ae52e27-8998-42fc-a634-25b24b76d41d

import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Theorems.hex_21.hex_93.Thm_exists_halmos_unitary_dilation

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

open Matrix TransducerLCU

private theorem unitary_submatrix_iff
    {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (e : S ≃ R) (U : Matrix R R ℂ) :
    U.submatrix e e ∈ Matrix.unitaryGroup S ℂ ↔ U ∈ Matrix.unitaryGroup R ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  change U.submatrix e e * (U.submatrix e e)ᴴ = 1 ↔ U * Uᴴ = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.submatrix_one_equiv e]
  constructor
  · intro h
    have hh := congrArg (fun A : Matrix S S ℂ => A.submatrix e.symm e.symm) h
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using hh
  · exact fun h => congrArg (fun M : Matrix R R ℂ => M.submatrix e e) h


open Matrix TransducerLCU

private theorem blockDiagonalUnitary
    {W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
    (M : B → Matrix W W ℂ) (h : ∀ b, M b ∈ Matrix.unitaryGroup W ℂ) :
    Matrix.blockDiagonal M ∈ Matrix.unitaryGroup (W × B) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change Matrix.blockDiagonal M * (Matrix.blockDiagonal M)ᴴ = 1
  rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  have hIdentity : (fun b => M b * (M b)ᴴ) = (1 : B → Matrix W W ℂ) := by
    funext b
    exact Matrix.mem_unitaryGroup_iff.mp (h b)
  change Matrix.blockDiagonal (fun b => M b * (M b)ᴴ) = 1
  rw [hIdentity, Matrix.blockDiagonal_one]

open Matrix TransducerLCU WithLp
open scoped Matrix.Norms.L2Operator

private noncomputable def matrixCLMInOrthonormalBasis
    {N E : Type} [Fintype N] [DecidableEq N] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    (b : OrthonormalBasis N ℂ E) :
    Matrix N N ℂ ≃⋆ₐ[ℂ] E →L[ℂ] E :=
  (LinearMap.toMatrixOrthonormal b).symm.trans
    { LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := E) (F' := E) with
      map_mul' := fun _ _ => rfl
      map_star' := LinearMap.adjoint_toContinuousLinearMap }

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 50000 in
private theorem finiteHalmosDilation {Sys : Type} [Fintype Sys] [DecidableEq Sys]
    (T : Matrix Sys Sys ℂ) (hT : ‖T‖ ≤ 1) :
    ∃ U : Matrix (Bool × Sys) (Bool × Sys) ℂ,
      U ∈ Matrix.unitaryGroup (Bool × Sys) ℂ ∧ blockOf U false = T := by
  classical
  let E := EuclideanSpace ℂ Sys
  let H := WithLp 2 (E × E)
  let Iso : EuclideanSpace ℂ (Sys ⊕ Sys) ≃ₗᵢ[ℂ] H :=
    PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℂ)
  let b := (EuclideanSpace.basisFun (Sys ⊕ Sys) ℂ).map Iso
  let matCLM := matrixCLMInOrthonormalBasis b
  obtain ⟨V, hV, hVsig⟩ :=
    exists_halmos_unitary_dilation (Matrix.toEuclideanCLM (𝕜 := ℂ) T)
      (by rwa [Matrix.l2_opNorm_toEuclideanCLM])
  let D := matCLM.symm V
  have hD : D ∈ Matrix.unitaryGroup (Sys ⊕ Sys) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change matCLM.symm V * star (matCLM.symm V) = 1
    change V ∈ unitary (H →L[ℂ] H) at hV
    calc
      _ = matCLM.symm V * matCLM.symm (star V) :=
        congrArg (fun X => matCLM.symm V * X) (matCLM.symm.map_star' V).symm
      _ = matCLM.symm (V * star V) := (matCLM.symm.map_mul' V (star V)).symm
      _ = matCLM.symm 1 := congrArg matCLM.symm hV.2
      _ = 1 := matCLM.symm.map_one
  let pairToSum : Bool × Sys ≃ Sys ⊕ Sys :=
    { toFun := fun x => if x.1 then Sum.inr x.2 else Sum.inl x.2
      invFun := fun x => x.elim (fun i => (false, i)) (fun i => (true, i))
      left_inv := by rintro ⟨_ | _, i⟩ <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }
  refine ⟨D.submatrix pairToSum pairToSum, (unitary_submatrix_iff _ _).mpr hD, ?_⟩
  have hIsoLeft (x : EuclideanSpace ℂ (Sys ⊕ Sys)) (i : Sys) :
      (Iso x).fst i = x (Sum.inl i) := rfl
  have hIsoRight (x : EuclideanSpace ℂ (Sys ⊕ Sys)) (i : Sys) :
      (Iso x).snd i = x (Sum.inr i) := rfl
  have hb (j : Sys) :
      b (Sum.inl j) = WithLp.toLp 2 ((EuclideanSpace.basisFun Sys ℂ) j, 0) := by
    change Iso ((EuclideanSpace.basisFun (Sys ⊕ Sys) ℂ) (Sum.inl j)) = _
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ E E).injective
    ext1
    · ext i
      change (Iso ((EuclideanSpace.basisFun (Sys ⊕ Sys) ℂ) (Sum.inl j))).fst i =
        (EuclideanSpace.basisFun Sys ℂ) j i
      rw [hIsoLeft]
      simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
    · ext i
      change (Iso ((EuclideanSpace.basisFun (Sys ⊕ Sys) ℂ) (Sum.inl j))).snd i = 0
      rw [hIsoRight]
      simp [EuclideanSpace.basisFun_apply]
  have hrepr (x : H) (i : Sys) : b.repr x (Sum.inl i) = x.fst i := by
    change (Iso.symm x) (Sum.inl i) = x.fst i
    rw [← hIsoLeft, LinearIsometryEquiv.apply_symm_apply]
  ext i j
  change D (Sum.inl i) (Sum.inl j) = T i j
  have hentry : D (Sum.inl i) (Sum.inl j) = b.repr (V (b (Sum.inl j))) (Sum.inl i) := by
    change (LinearMap.toMatrix b.toBasis b.toBasis (V : H →ₗ[ℂ] H))
      (Sum.inl i) (Sum.inl j) = _
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [hentry, hrepr, hb, hVsig]
  change ((Matrix.toEuclideanCLM (𝕜 := ℂ) T) ((EuclideanSpace.basisFun Sys ℂ) j)) i = T i j
  rw [Matrix.ofLp_toEuclideanCLM]
  simp [EuclideanSpace.basisFun_apply, Matrix.mulVec_single]

open Matrix WithLp
open scoped InnerProductSpace

private theorem unitaryPrepWeights {B : Type} [Fintype B] [DecidableEq B]
    (b0 : B) (q : B → ℝ) (hq : ∀ b, 0 ≤ q b) (hs : ∑ b, q b = 1) :
    ∃ U : Matrix B B ℂ, U ∈ Matrix.unitaryGroup B ℂ ∧
      ∀ b, U b b0 = (Real.sqrt (q b) : ℂ) := by
  let E := EuclideanSpace ℂ B
  let x : E := toLp 2 (fun b => (Real.sqrt (q b) : ℂ))
  have hnorm : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ b, ‖(Real.sqrt (q b) : ℂ)‖ ^ 2) = 1
    simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt, hq, hs]
  let s : Set B := {b0}
  have hx : Orthonormal ℂ (s.domRestrict (fun _ => x)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := by
      apply Subtype.ext
      exact i.property.trans j.property.symm
    subst j
    simp [Set.domRestrict, inner_self_eq_norm_sq_to_K, hnorm]
  have hdim : Module.finrank ℂ E = Fintype.card B :=
    Module.finrank_eq_card_basis (EuclideanSpace.basisFun B ℂ).toBasis
  obtain ⟨b, hb⟩ := hx.exists_orthonormalBasis_extension_of_card_eq hdim
  let std := EuclideanSpace.basisFun B ℂ
  use std.toBasis.toMatrix b, std.toMatrix_orthonormalBasis_mem_unitary b
  intro i
  rw [Module.Basis.toMatrix_apply, hb b0 rfl]
  rfl

open Matrix TransducerLCU

private theorem weightedBlockDiagonal
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (U : Matrix B B ℂ) (b0 : B) (q : B → ℝ)
    (hq : ∀ b, 0 ≤ q b) (hcol : ∀ b, U b b0 = (Real.sqrt (q b) : ℂ))
    (K : B → Matrix A A ℂ) (x y : A) :
    let prep := (Matrix.blockDiagonal (fun _ : A => U)).submatrix
      (Equiv.prodComm A B) (Equiv.prodComm A B)
    (prepᴴ * Matrix.blockDiagonal K * prep) (x,b0) (y,b0) =
      ∑ b, (q b : ℂ) * K b x y := by
  intro prep
  have hp (p r : A × B) : prep p r = if p.1 = r.1 then U p.2 r.2 else 0 := by
    change (Matrix.blockDiagonal (fun _ : A => U)) (p.2, p.1) (r.2, r.1) = _
    rw [Matrix.blockDiagonal_apply]
  have hleft (p r : A × B) : (prepᴴ * Matrix.blockDiagonal K) p r =
      (star (U r.2 p.2)) * K r.2 p.1 r.1 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.conjTranspose_apply, hp, Matrix.blockDiagonal_apply]
    simp [apply_ite, Finset.sum_ite_eq', ite_mul]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hleft, hp, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl
  intro b _
  rw [hcol, Complex.star_def, Complex.conj_ofReal]
  calc
    _ = ((Real.sqrt (q b) : ℂ) * (Real.sqrt (q b) : ℂ)) * K b x y := by ring
    _ = _ := by
      rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hq b)]

theorem solution
    (Sys Sig Ix Slots : Type) [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
    [Fintype Ix] [DecidableEq Ix] [Fintype Slots] [DecidableEq Slots]
    (sig0 : Sig) (seed : Slots) (F : Matrix Sys Sys ℂ) (v : Ix → ℝ)
    (hF : ‖F‖ ≤ 1 / 2) (hv : ∀ j, 0 ≤ v j) (hSum : ∑ j, v j ≤ 1 / 2) :
    let Spec := Slots × (Bool × Option (Option Ix))
    let R := (Sig × Sys) × Spec
    ∃ prep post : Matrix R R ℂ,
      prep ∈ Matrix.unitaryGroup R ℂ ∧ post ∈ Matrix.unitaryGroup R ℂ ∧
      ∀ M : Spec → Matrix (Sig × Sys) (Sig × Sys) ℂ,
        (∀ bit, M (seed, (bit, none)) = 1 ∧ M (seed, (bit, some none)) = 1) →
        (post * Matrix.blockDiagonal M * prep).submatrix
            (fun i : Sys => ((sig0, i), (seed, (false, none))))
            (fun i : Sys => ((sig0, i), (seed, (false, none)))) =
          F + ∑ j, (v j : ℂ) • blockOf (M (seed, (false, some (some j)))) sig0 := by
  classical
  dsimp only
  let W := Sig × Sys
  let B := Option (Option Ix)
  let A := W × (Slots × Bool)
  let R := W × (Slots × (Bool × B))
  let eta : R ≃ A × B :=
    { toFun := fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2)
      invFun := fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let q : B → ℝ
    | none => 1 / 2
    | some none => 1 / 2 - ∑ j, v j
    | some (some j) => v j
  have hq (b : B) : 0 ≤ q b := by
    rcases b with _ | (_ | j)
    · norm_num [q]
    · exact sub_nonneg.mpr hSum
    · exact hv j
  have hqsum : ∑ b, q b = 1 := by
    change (∑ b : Option (Option Ix), q b) = 1
    rw [Fintype.sum_option, Fintype.sum_option]
    change 1 / 2 + ((1 / 2 - ∑ j, v j) + ∑ j, v j) = 1
    ring
  obtain ⟨U, hU, hCol⟩ := unitaryPrepWeights (none : B) q hq hqsum
  have hF2 : ‖(2 : ℂ) • F‖ ≤ 1 := by
    rw [norm_smul]
    norm_num
    linarith
  obtain ⟨UF, hUF, hFblock⟩ := finiteHalmosDilation ((2 : ℂ) • F) hF2
  obtain ⟨UZ, hUZ, hZblock⟩ := finiteHalmosDilation (0 : Matrix Sys Sys ℂ) (by simp)
  let rho : A ≃ (Bool × Sys) × (Sig × Slots) :=
    { toFun := fun x => ((x.2.2, x.1.2), x.1.1, x.2.1)
      invFun := fun x => ((x.2.1, x.1.2), x.2.2, x.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Lift (U0 : Matrix (Bool × Sys) (Bool × Sys) ℂ) : Matrix A A ℂ :=
    (Matrix.blockDiagonal (fun _ : Sig × Slots => U0)).submatrix rho rho
  have hLift (U0) (hU0 : U0 ∈ Matrix.unitaryGroup (Bool × Sys) ℂ) :
      Lift U0 ∈ Matrix.unitaryGroup A ℂ :=
    (unitary_submatrix_iff _ _).mpr (blockDiagonalUnitary _ (fun _ => hU0))
  let Extra : B → Matrix A A ℂ
    | none => Lift UF
    | some none => Lift UZ
    | some (some _) => 1
  have hExtra (b : B) : Extra b ∈ Matrix.unitaryGroup A ℂ := by
    rcases b with _ | (_ | j)
    · exact hLift _ hUF
    · exact hLift _ hUZ
    · exact (Matrix.unitaryGroup A ℂ).one_mem
  let pre := (Matrix.blockDiagonal (fun _ : A => U)).submatrix
    (Equiv.prodComm A B) (Equiv.prodComm A B)
  let aux := Matrix.blockDiagonal Extra
  have hpre : pre ∈ Matrix.unitaryGroup (A × B) ℂ :=
    (unitary_submatrix_iff _ _).mpr (blockDiagonalUnitary _ (fun _ => hU))
  have haux : aux ∈ Matrix.unitaryGroup (A × B) ℂ := blockDiagonalUnitary _ hExtra
  have hpreStar : preᴴ ∈ Matrix.unitaryGroup (A × B) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change preᴴ * (preᴴ)ᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hpre
  refine ⟨pre.submatrix eta eta, (preᴴ * aux).submatrix eta eta,
    (unitary_submatrix_iff _ _).mpr hpre,
    (unitary_submatrix_iff _ _).mpr ((Matrix.unitaryGroup _ ℂ).mul_mem hpreStar haux), ?_⟩
  intro M hIdle
  let m (b : B) : Matrix A A ℂ :=
    Matrix.blockDiagonal (fun s : Slots × Bool => M (s.1, s.2, b))
  have hLayout : (Matrix.blockDiagonal m).submatrix eta eta = Matrix.blockDiagonal M := by
    ext x y
    rcases x with ⟨⟨a,i⟩,s,e,b⟩
    rcases y with ⟨⟨a',i'⟩,s',e',b'⟩
    by_cases hB : b = b'
    · subst b'
      simp only [Matrix.submatrix_apply, eta, Equiv.coe_fn_mk, Matrix.blockDiagonal_apply,
        if_true, m, Prod.mk.injEq, and_true]
    · simp [Matrix.submatrix_apply, eta, Matrix.blockDiagonal_apply, hB]
  rw [← hLayout, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    mul_assoc preᴴ aux, ← Matrix.blockDiagonal_mul]
  ext i j
  let x : A := ((sig0, i), seed, false)
  let y : A := ((sig0, j), seed, false)
  change (preᴴ * Matrix.blockDiagonal (fun b => Extra b * m b) * pre) (x, none) (y, none) = _
  rw [show (preᴴ * Matrix.blockDiagonal (fun b => Extra b * m b) * pre) (x, none) (y, none) =
      ∑ b, (q b : ℂ) * (Extra b * m b) x y from weightedBlockDiagonal U none q hq hCol _ x y]
  have hcolIdle (b : B) (hb : M (seed, false, b) = 1) (z : A) :
      m b z y = (1 : Matrix A A ℂ) z y := by
    change (Matrix.blockDiagonal (fun s : Slots × Bool => M (s.1, s.2, b))) z y = _
    rw [Matrix.blockDiagonal_apply]
    by_cases hz : z.2 = (seed, false)
    · simp only [y, hz, if_true, hb, Matrix.one_apply]
      by_cases h : z.1 = (sig0, j)
      · have hall : z = ((sig0, j), (seed, false)) := Prod.ext h hz
        simp only [hall, if_true]
      · have hnot : z ≠ ((sig0, j), (seed, false)) := fun h' => h (congrArg Prod.fst h')
        simp only [h, hnot, if_false]
    · have hne : z ≠ y := fun hz' => hz (congrArg Prod.snd hz')
      simp only [show z.2 ≠ y.2 from hz, if_false, Matrix.one_apply, hne]
  have hstepIdle (b : B) (hb : M (seed, false, b) = 1) :
      (Extra b * m b) x y = Extra b x y := by
    calc
      _ = (Extra b * (1 : Matrix A A ℂ)) x y := by simp_rw [Matrix.mul_apply, hcolIdle b hb]
      _ = _ := by rw [mul_one]
  have htermF : (Extra none * m none) x y = 2 * F i j := by
    rw [hstepIdle _ (hIdle false).1]
    have hblock := congrFun (congrFun hFblock i) j
    change UF (false, i) (false, j) = 2 * F i j at hblock
    simpa [Extra, Lift, x, y, rho, Matrix.blockDiagonal_apply] using hblock
  have htermZ : (Extra (some none) * m (some none)) x y = 0 := by
    rw [hstepIdle _ (hIdle false).2]
    have hblock := congrFun (congrFun hZblock i) j
    change UZ (false, i) (false, j) = 0 at hblock
    simpa [Extra, Lift, x, y, rho, Matrix.blockDiagonal_apply] using hblock
  have hterm (k : Ix) : (Extra (some (some k)) * m (some (some k))) x y =
      blockOf (M (seed, false, some (some k))) sig0 i j := by
    simp [Extra, m, x, y, blockOf, Matrix.blockDiagonal_apply]
  change (∑ b : Option (Option Ix), (q b : ℂ) * (Extra b * m b) x y) = _
  rw [Fintype.sum_option, Fintype.sum_option, htermF, htermZ]
  simp only [hterm, q, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, mul_zero, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring
