-- Prove2me | solution 1 for PolynomialPackingMM.IntegerRecursion.shape_isomorphism
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:19:37.017526+00:00
-- url     : https://prove2.me/submissions/57615e44-78ad-48d1-a8a3-dd9487e514c6

import Definitions.hex_0d.hex_7e.Def_PolynomialPackingMM_IntegerRecursion_PackingOperations

open PolynomialPackingMM.IntegerRecursion
open scoped BigOperators

namespace P2M_866a3514

open PolynomialPackingMM.IntegerRecursion

lemma rs_refl {m : ℕ} (I : Finset (Exponent m)) :
    renameSupport (Equiv.refl (Fin m)) I = I := by
  unfold renameSupport
  simp

lemma rs_trans {m n k : ℕ} (π : Fin m ≃ Fin n) (π' : Fin n ≃ Fin k) (I : Finset (Exponent m)) :
    renameSupport (π.trans π') I = renameSupport π' (renameSupport π I) := by
  unfold renameSupport
  rw [Finset.image_image]
  rfl

lemma rs_symm {m n : ℕ} (π : Fin m ≃ Fin n) (I : Finset (Exponent m)) :
    renameSupport π.symm (renameSupport π I) = I := by
  rw [← rs_trans, Equiv.self_trans_symm, rs_refl]

lemma neg_rs {m n : ℕ} (π : Fin m ≃ Fin n) (I : Finset (Exponent m)) :
    negativeSupport (renameSupport π I) = renameSupport π (negativeSupport I) := by
  unfold negativeSupport renameSupport
  rw [Finset.image_image, Finset.image_image]
  rfl

lemma neg_tensor {m n : ℕ} (I : Finset (Exponent m)) (J : Finset (Exponent n)) :
    negativeSupport (tensorSupport I J) =
      tensorSupport (negativeSupport I) (negativeSupport J) := by
  unfold negativeSupport tensorSupport
  rw [← Finset.prodMap_image_product, Finset.image_image, Finset.image_image]
  congr 1
  funext e
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [appendExponent]
  · simp [appendExponent]

def sumPerm {m n m' n' : ℕ} (π : Fin m ≃ Fin n) (π' : Fin m' ≃ Fin n') :
    Fin (m + m') ≃ Fin (n + n') :=
  finSumFinEquiv.symm.trans ((π.sumCongr π').trans finSumFinEquiv)

lemma rs_tensor {m n m' n' : ℕ} (π : Fin m ≃ Fin n) (π' : Fin m' ≃ Fin n')
    (I : Finset (Exponent m)) (J : Finset (Exponent m')) :
    renameSupport (sumPerm π π') (tensorSupport I J) =
      tensorSupport (renameSupport π I) (renameSupport π' J) := by
  unfold renameSupport tensorSupport
  rw [← Finset.prodMap_image_product, Finset.image_image, Finset.image_image]
  congr 1
  funext e
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [sumPerm, appendExponent]
  · simp [sumPerm, appendExponent]

lemma rs_comm {m n : ℕ} (I : Finset (Exponent m)) (J : Finset (Exponent n)) :
    renameSupport (finAddFlip : Fin (m + n) ≃ Fin (n + m)) (tensorSupport I J) =
      tensorSupport J I := by
  unfold renameSupport tensorSupport
  rw [Finset.image_image]
  have hs : J ×ˢ I = (I ×ˢ J).image Prod.swap := by
    rw [Finset.image_swap_product]
  rw [hs, Finset.image_image]
  congr 1
  funext e
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have h1 : (finAddFlip : Fin (m + n) ≃ Fin (n + m)).symm (Fin.castAdd m i) = Fin.natAdd m i := by
      rw [Equiv.symm_apply_eq]; simp
    simp [appendExponent, h1]
  · have h1 : (finAddFlip : Fin (m + n) ≃ Fin (n + m)).symm (Fin.natAdd n i) = Fin.castAdd n i := by
      rw [Equiv.symm_apply_eq]; simp
    simp [appendExponent, h1]

lemma app_eq_append {m n : ℕ} (u : Exponent m) (v : Exponent n) :
    appendExponent u v = Fin.append u v := rfl

lemma rs_assoc {m n k : ℕ} (I : Finset (Exponent m)) (J : Finset (Exponent n))
    (K : Finset (Exponent k)) :
    renameSupport (finCongr (Nat.add_assoc m n k)) (tensorSupport (tensorSupport I J) K) =
      tensorSupport I (tensorSupport J K) := by
  ext x
  simp only [renameSupport, tensorSupport, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨y, ⟨w, c, ⟨⟨a, b, ⟨ha, hb⟩, rfl⟩, hc⟩, rfl⟩, rfl⟩
    refine ⟨a, appendExponent b c, ⟨ha, ⟨b, c, ⟨hb, hc⟩, rfl⟩⟩, ?_⟩
    funext j
    simp only [app_eq_append, finCongr_symm, finCongr_apply]
    rw [Fin.append_assoc]
    simp
  · rintro ⟨a, w, ⟨ha, ⟨b, c, ⟨hb, hc⟩, rfl⟩⟩, rfl⟩
    refine ⟨appendExponent (appendExponent a b) c, ⟨appendExponent a b, c, ⟨⟨a, b, ⟨ha, hb⟩, rfl⟩, hc⟩, rfl⟩, ?_⟩
    funext j
    simp only [app_eq_append, finCongr_symm, finCongr_apply]
    rw [Fin.append_assoc]
    simp

lemma roles_tensor (P Q : Shape) (i : Fin 3) :
    (P.tensor Q).roles i = tensorSupport (P.roles i) (Q.roles i) := by
  fin_cases i
  · rfl
  · rfl
  · show negativeSupport (tensorSupport P.output Q.output) = _
    rw [neg_tensor]
    rfl

lemma roles_rename (P Q : Shape) (π : Fin P.numVars ≃ Fin Q.numVars)
    (hl : Q.left = renameSupport π P.left) (hr : Q.right = renameSupport π P.right)
    (ho : Q.output = renameSupport π P.output) (i : Fin 3) :
    Q.roles i = renameSupport π (P.roles i) := by
  fin_cases i
  · exact hl
  · exact hr
  · show negativeSupport Q.output = renameSupport π (negativeSupport P.output)
    rw [ho, neg_rs]

theorem part1 : ∀ P : Shape, P.Isomorphic P := fun P =>
  ⟨Equiv.refl _, (rs_refl _).symm, (rs_refl _).symm, (rs_refl _).symm⟩

theorem part2 : ∀ P Q : Shape, P.Isomorphic Q → Q.Isomorphic P := by
  rintro P Q ⟨π, hl, hr, ho⟩
  exact ⟨π.symm, by rw [hl, rs_symm], by rw [hr, rs_symm], by rw [ho, rs_symm]⟩

theorem part3 : ∀ P Q R : Shape, P.Isomorphic Q → Q.Isomorphic R → P.Isomorphic R := by
  rintro P Q R ⟨π, hl, hr, ho⟩ ⟨π', hl', hr', ho'⟩
  exact ⟨π.trans π', by rw [hl', hl, rs_trans], by rw [hr', hr, rs_trans],
    by rw [ho', ho, rs_trans]⟩

theorem part4 : ∀ P Q R : Shape, ((P.tensor Q).tensor R).Isomorphic (P.tensor (Q.tensor R)) := by
  intro P Q R
  exact ⟨finCongr (Nat.add_assoc _ _ _), (rs_assoc _ _ _).symm, (rs_assoc _ _ _).symm,
    (rs_assoc _ _ _).symm⟩

theorem part5 : ∀ P Q : Shape, (P.tensor Q).Isomorphic (Q.tensor P) := by
  intro P Q
  exact ⟨finAddFlip, (rs_comm _ _).symm, (rs_comm _ _).symm, (rs_comm _ _).symm⟩

theorem part6 : ∀ (P Q : Shape) (σ : Equiv.Perm (Fin 3)),
    ((P.tensor Q).exchange σ).Isomorphic ((P.exchange σ).tensor (Q.exchange σ)) := by
  intro P Q σ
  refine ⟨Equiv.refl (Fin (P.numVars + Q.numVars)), ?_, ?_, ?_⟩
  · show tensorSupport (P.roles (σ.symm 0)) (Q.roles (σ.symm 0)) =
      renameSupport (Equiv.refl _) ((P.tensor Q).roles (σ.symm 0))
    rw [rs_refl, roles_tensor]
  · show tensorSupport (P.roles (σ.symm 1)) (Q.roles (σ.symm 1)) =
      renameSupport (Equiv.refl _) ((P.tensor Q).roles (σ.symm 1))
    rw [rs_refl, roles_tensor]
  · show tensorSupport (negativeSupport (P.roles (σ.symm 2)))
      (negativeSupport (Q.roles (σ.symm 2))) =
      renameSupport (Equiv.refl _) (negativeSupport ((P.tensor Q).roles (σ.symm 2)))
    rw [rs_refl, roles_tensor]
    exact (neg_tensor _ _).symm

theorem part7 : ∀ (P Q : Shape) (σ : Equiv.Perm (Fin 3)), P.Isomorphic Q →
    (P.exchange σ).Isomorphic (Q.exchange σ) := by
  rintro P Q σ ⟨π, hl, hr, ho⟩
  refine ⟨π, ?_, ?_, ?_⟩
  · exact roles_rename P Q π hl hr ho _
  · exact roles_rename P Q π hl hr ho _
  · show negativeSupport (Q.roles (σ.symm 2)) = renameSupport π (negativeSupport (P.roles (σ.symm 2)))
    rw [roles_rename P Q π hl hr ho, neg_rs]

theorem part8 : ∀ P Q P' Q' : Shape, P.Isomorphic Q → P'.Isomorphic Q' →
    (P.tensor P').Isomorphic (Q.tensor Q') := by
  rintro P Q P' Q' ⟨π, hl, hr, ho⟩ ⟨π', hl', hr', ho'⟩
  refine ⟨sumPerm π π', ?_, ?_, ?_⟩
  · show tensorSupport Q.left Q'.left = renameSupport (sumPerm π π') (tensorSupport P.left P'.left)
    rw [rs_tensor, hl, hl']
  · show tensorSupport Q.right Q'.right = renameSupport (sumPerm π π') (tensorSupport P.right P'.right)
    rw [rs_tensor, hr, hr']
  · show tensorSupport Q.output Q'.output =
      renameSupport (sumPerm π π') (tensorSupport P.output P'.output)
    rw [rs_tensor, ho, ho']


/-! ## Key transport -/

def listMap {m n : ℕ} (π : Fin m ≃ Fin n) (l : List ℤ) : List ℤ :=
  if l.length = m then List.ofFn (fun j : Fin n => l.getD (π.symm j) 0) else l

lemma getD_ofFn' {m : ℕ} (e : Fin m → ℤ) (k : Fin m) : (List.ofFn e).getD k 0 = e k := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

lemma listMap_ofFn {m n : ℕ} (π : Fin m ≃ Fin n) (e : Fin m → ℤ) :
    listMap π (List.ofFn e) = List.ofFn (fun j => e (π.symm j)) := by
  unfold listMap
  rw [if_pos List.length_ofFn]
  congr 1
  funext j
  exact getD_ofFn' e (π.symm j)

lemma exists_ofFn {m : ℕ} (l : List ℤ) (h : l.length = m) :
    ∃ e : Fin m → ℤ, l = List.ofFn e := by
  subst h
  exact ⟨fun i => l[i], List.ofFn_getElem.symm⟩

lemma listMap_inv {m n : ℕ} (π : Fin m ≃ Fin n) (l : List ℤ) :
    listMap π.symm (listMap π l) = l := by
  have hmn : m = n := by simpa using Fintype.card_congr π
  subst hmn
  by_cases hl : l.length = m
  · obtain ⟨e, rfl⟩ := exists_ofFn l hl
    rw [listMap_ofFn, listMap_ofFn]
    simp
  · unfold listMap
    rw [if_neg hl, if_neg hl]

def keyEquiv {m n : ℕ} (π : Fin m ≃ Fin n) : Key ≃ Key where
  toFun k := (listMap π k.1, k.2)
  invFun k := (listMap π.symm k.1, k.2)
  left_inv k := by simp [listMap_inv]
  right_inv k := by
    have := listMap_inv π.symm k.1
    rw [Equiv.symm_symm] at this
    simp [this]

lemma keyEquiv_ofFn {m n : ℕ} (π : Fin m ≃ Fin n) (e : Fin m → ℤ) (i j : ℕ) :
    keyEquiv π (List.ofFn e, i, j) = (List.ofFn (fun j => e (π.symm j)), i, j) := by
  show (listMap π (List.ofFn e), (i, j)) = _
  rw [listMap_ofFn]

lemma mem_ck {m : ℕ} (I : Finset (Exponent m)) (p q : ℕ) (k : Key) :
    k ∈ coefficientKeys I p q ↔ ∃ e ∈ I, ∃ i < p, ∃ j < q, k = (List.ofFn e, i, j) := by
  unfold coefficientKeys
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨e, i, j, ⟨⟨he, hi⟩, hj⟩, rfl⟩
    exact ⟨e, he, i, hi, j, hj, rfl⟩
  · rintro ⟨e, he, i, hi, j, hj, rfl⟩
    exact ⟨e, i, j, ⟨⟨he, hi⟩, hj⟩, rfl⟩

lemma ck_rename {m n : ℕ} (π : Fin m ≃ Fin n) (I : Finset (Exponent m)) (p q : ℕ) :
    coefficientKeys (renameSupport π I) p q =
      (coefficientKeys I p q).map (keyEquiv π).toEmbedding := by
  ext k
  rw [Finset.mem_map_equiv, mem_ck, mem_ck]
  constructor
  · rintro ⟨e', he', i, hi, j, hj, rfl⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
    refine ⟨e, he, i, hi, j, hj, ?_⟩
    rw [Equiv.symm_apply_eq, keyEquiv_ofFn]
  · rintro ⟨e, he, i, hi, j, hj, hk⟩
    rw [Equiv.symm_apply_eq, keyEquiv_ofFn] at hk
    exact ⟨_, Finset.mem_image_of_mem _ he, i, hi, j, hj, hk⟩

lemma zipWith_ofFn' {n : ℕ} (a b : Fin n → ℤ) :
    List.zipWith (· + ·) (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => a i + b i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

lemma lc_rename {m n : ℕ} (π : Fin m ≃ Fin n) (eo ea eb : Fin m → ℤ) (oi oj ai aj bi bj : ℕ) :
    localCoefficient (List.ofFn (fun j => eo (π.symm j)), oi, oj)
      (List.ofFn (fun j => ea (π.symm j)), ai, aj) (List.ofFn (fun j => eb (π.symm j)), bi, bj) =
    localCoefficient (List.ofFn eo, oi, oj) (List.ofFn ea, ai, aj) (List.ofFn eb, bi, bj) := by
  have key : ((fun j => eo (π.symm j)) = fun j => ea (π.symm j) + eb (π.symm j)) ↔
      (eo = fun i => ea i + eb i) := by
    constructor
    · intro h; funext i; simpa using congrFun h (π i)
    · intro h; funext j; simp [h]
  unfold localCoefficient
  simp only [zipWith_ofFn', List.ofFn_inj, key]

/-- key-transport data for one task -/
structure KT (P Q : SelectedProduct) (g : Key ≃ Key) : Prop where
  hl : Q.leftKeys = P.leftKeys.map g.toEmbedding
  hr : Q.rightKeys = P.rightKeys.map g.toEmbedding
  ho : Q.outputKeys = P.outputKeys.map g.toEmbedding
  hc : ∀ o ∈ P.outputKeys, ∀ a ∈ P.leftKeys, ∀ b ∈ P.rightKeys,
    localCoefficient (g o) (g a) (g b) = localCoefficient o a b

lemma iso_KT' (P Q : SelectedProduct) (he : P.edge = Q.edge)
    (π : Fin P.shape.numVars ≃ Fin Q.shape.numVars)
    (hl : Q.shape.left = renameSupport π P.shape.left)
    (hr : Q.shape.right = renameSupport π P.shape.right)
    (ho : Q.shape.output = renameSupport π P.shape.output) : KT P Q (keyEquiv π) where
  hl := by
    unfold SelectedProduct.leftKeys SelectedProduct.p SelectedProduct.q
    rw [hl, ← he]
    exact ck_rename π _ _ _
  hr := by
    unfold SelectedProduct.rightKeys SelectedProduct.q SelectedProduct.r
    rw [hr, ← he]
    exact ck_rename π _ _ _
  ho := by
    unfold SelectedProduct.outputKeys SelectedProduct.p SelectedProduct.r
    rw [ho, ← he]
    exact ck_rename π _ _ _
  hc := by
    intro o hO a hA b hB
    obtain ⟨eo, -, i1, -, j1, -, rfl⟩ := (mem_ck _ _ _ _).1 hO
    obtain ⟨ea, -, i2, -, j2, -, rfl⟩ := (mem_ck _ _ _ _).1 hA
    obtain ⟨eb, -, i3, -, j3, -, rfl⟩ := (mem_ck _ _ _ _).1 hB
    rw [keyEquiv_ofFn, keyEquiv_ofFn, keyEquiv_ofFn]
    exact lc_rename π eo ea eb _ _ _ _ _ _

def subEquiv {s t : Finset Key} (g : Key ≃ Key) (h : t = s.map g.toEmbedding) :
    {k // k ∈ s} ≃ {k // k ∈ t} :=
  g.subtypeEquiv (fun k => by rw [h, Finset.mem_map_equiv, Equiv.symm_apply_apply])

def idxEquiv (K : SelectedProduct → Finset Key) {T T' : Tasks} (hlen : T.length = T'.length)
    (G : Fin T.length → Key ≃ Key)
    (hK : ∀ i, K (T'.get (finCongr hlen i)) = (K (T.get i)).map (G i).toEmbedding) :
    (Σ i : Fin T.length, {k // k ∈ K (T.get i)}) ≃
      (Σ i : Fin T'.length, {k // k ∈ K (T'.get i)}) :=
  Equiv.sigmaCongr (finCongr hlen) (fun i => subEquiv (G i) (hK i))

lemma tc_idx {T T' : Tasks} (hlen : T.length = T'.length) (G : Fin T.length → Key ≃ Key)
    (h : ∀ i, KT (T.get i) (T'.get (finCongr hlen i)) (G i))
    (o : OutputIndex T) (a : LeftIndex T) (b : RightIndex T) :
    targetCoefficient T' (idxEquiv SelectedProduct.outputKeys hlen G (fun i => (h i).ho) o)
      (idxEquiv SelectedProduct.leftKeys hlen G (fun i => (h i).hl) a)
      (idxEquiv SelectedProduct.rightKeys hlen G (fun i => (h i).hr) b) =
    targetCoefficient T o a b := by
  obtain ⟨i, ko, hko⟩ := o
  obtain ⟨j, ka, hka⟩ := a
  obtain ⟨l, kb, hkb⟩ := b
  show (if finCongr hlen i = finCongr hlen j ∧ finCongr hlen i = finCongr hlen l then
      localCoefficient (G i ko) (G j ka) (G l kb) else 0) =
    (if i = j ∧ i = l then localCoefficient ko ka kb else 0)
  simp only [EmbeddingLike.apply_eq_iff_eq]
  by_cases hij : i = j ∧ i = l
  · obtain ⟨rfl, rfl⟩ := hij
    rw [if_pos (And.intro rfl rfl), if_pos (And.intro rfl rfl)]
    exact (h i).hc ko hko ka hka kb hkb
  · rw [if_neg hij, if_neg hij]

lemma packing_transport {T S T' S' : Tasks} (mode : Mode)
    (eLT : LeftIndex T ≃ LeftIndex T') (eRT : RightIndex T ≃ RightIndex T')
    (eOT : OutputIndex T ≃ OutputIndex T')
    (eLS : LeftIndex S ≃ LeftIndex S') (eRS : RightIndex S ≃ RightIndex S')
    (eOS : OutputIndex S ≃ OutputIndex S')
    (hT : ∀ o a b, targetCoefficient T' (eOT o) (eLT a) (eRT b) = targetCoefficient T o a b)
    (hS : ∀ o a b, targetCoefficient S' (eOS o) (eLS a) (eRS b) = targetCoefficient S o a b)
    (h : HasPacking mode T S) : HasPacking mode T' S' := by
  obtain ⟨D, hD⟩ := h
  let D' : PackingData T' S' :=
    { left := fun x' a' => D.left (eLS.symm x') (eLT.symm a')
      right := fun y' b' => D.right (eRS.symm y') (eRT.symm b')
      decode := fun o' c' => D.decode (eOT.symm o') (eOS.symm c') }
  have hcoef : ∀ o' a' b', D'.coefficient o' a' b' =
      D.coefficient (eOT.symm o') (eLT.symm a') (eRT.symm b') := by
    intro o' a' b'
    unfold PackingData.coefficient
    rw [← eOS.sum_comp]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [← eLS.sum_comp]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← eRS.sum_comp]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp only [D', Equiv.symm_apply_apply, hS]
  refine ⟨D', ?_⟩
  cases mode with
  | exact =>
    obtain ⟨hl, hr, hd, hc⟩ := hD
    refine ⟨fun x a => hl _ _, fun y b => hr _ _, fun o c => hd _ _, fun o' a' b' => ?_⟩
    rw [hcoef, hc, ← hT, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  | approximate =>
    intro o' a' b'
    have := hD (eOT.symm o') (eLT.symm a') (eRT.symm b')
    rw [hcoef]
    rw [← hT (eOT.symm o') (eLT.symm a') (eRT.symm b')] at this
    simpa only [Equiv.apply_symm_apply] using this

lemma slt_transport {T T' : Tasks} (g : Key ≃ Key)
    (eLT : LeftIndex T ≃ LeftIndex T') (eRT : RightIndex T ≃ RightIndex T')
    (eOT : OutputIndex T ≃ OutputIndex T')
    (hT : ∀ o a b, targetCoefficient T' (eOT o) (eLT a) (eRT b) = targetCoefficient T o a b)
    (hgT : ∀ x, (eLT x).2.val = g x.2.val) (o' : OutputIndex T') (a' : Key)
    (b' : RightIndex T') :
    sameLeftTarget T' o' a' b' = sameLeftTarget T (eOT.symm o') (g.symm a') (eRT.symm b') := by
  unfold sameLeftTarget
  rw [← eLT.sum_comp]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hgT]
  have hiff : (g x.2.val = a') ↔ (x.2.val = g.symm a') := by
    constructor
    · rintro rfl; simp
    · rintro h; rw [h]; simp
  by_cases hx : x.2.val = g.symm a'
  · rw [if_pos (hiff.2 hx), if_pos hx, ← hT, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rw [if_neg (mt hiff.1 hx), if_neg hx]

lemma sl_transport {T S T' S' : Tasks} (mode : Mode) (g : Key ≃ Key)
    (eLT : LeftIndex T ≃ LeftIndex T') (eRT : RightIndex T ≃ RightIndex T')
    (eOT : OutputIndex T ≃ OutputIndex T')
    (eLS : LeftIndex S ≃ LeftIndex S') (eRS : RightIndex S ≃ RightIndex S')
    (eOS : OutputIndex S ≃ OutputIndex S')
    (hT : ∀ o a b, targetCoefficient T' (eOT o) (eLT a) (eRT b) = targetCoefficient T o a b)
    (hS : ∀ o a b, targetCoefficient S' (eOS o) (eLS a) (eRS b) = targetCoefficient S o a b)
    (hgT : ∀ x, (eLT x).2.val = g x.2.val) (hgS : ∀ x, (eLS x).2.val = g x.2.val)
    (hsame : SameLeftSpaces T S → SameLeftSpaces T' S')
    (h : HasSLPacking mode T S) : HasSLPacking mode T' S' := by
  obtain ⟨D, hsame0, hD⟩ := h
  let D' : SLPackingData T' S' :=
    { right := fun y' b' => D.right (eRS.symm y') (eRT.symm b')
      decode := fun o' c' => D.decode (eOT.symm o') (eOS.symm c') }
  have hcoef : ∀ o' a' b', D'.coefficient o' a' b' =
      D.coefficient (eOT.symm o') (g.symm a') (eRT.symm b') := by
    intro o' a' b'
    unfold SLPackingData.coefficient
    rw [← eOS.sum_comp]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [← eRS.sum_comp]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [slt_transport g eLS eRS eOS hS hgS]
    simp only [D', Equiv.symm_apply_apply]
  refine ⟨D', hsame hsame0, ?_⟩
  cases mode with
  | exact =>
    obtain ⟨hr, hd, hc⟩ := hD
    refine ⟨fun y b => hr _ _, fun o c => hd _ _, fun o' a' b' => ?_⟩
    rw [hcoef, hc, slt_transport g eLT eRT eOT hT hgT]
  | approximate =>
    intro o' a' b'
    rw [hcoef, slt_transport g eLT eRT eOT hT hgT]
    exact hD _ _ _

lemma mem_transport {T T' : Tasks} {R : SelectedProduct → SelectedProduct → Prop}
    (h : List.Forall₂ R T T') {Q : SelectedProduct} (hQ : Q ∈ T') : ∃ P ∈ T, R P Q := by
  induction h with
  | nil => simp at hQ
  | @cons a b l₁ l₂ hab _ ih =>
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact ⟨a, List.mem_cons_self .., hab⟩
    · obtain ⟨P, hP, hR⟩ := ih hQ
      exact ⟨P, List.mem_cons_of_mem _ hP, hR⟩

lemma same_transport {T S T' S' : Tasks} (g : Key ≃ Key)
    (hT : List.Forall₂ (fun P Q => KT P Q g) T T') (hS : List.Forall₂ (fun P Q => KT P Q g) S S')
    (h : SameLeftSpaces T S) : SameLeftSpaces T' S' := by
  have hTS : List.Forall₂ (fun P Q => KT P Q g) (T ++ S) (T' ++ S') := List.rel_append hT hS
  intro P' hP' Q' hQ'
  obtain ⟨P, hP, hPP'⟩ := mem_transport hTS hP'
  obtain ⟨Q, hQ, hQQ'⟩ := mem_transport hTS hQ'
  rw [hPP'.hl, hQQ'.hl, h P hP Q hQ]

lemma forall₂_choose {T T' : Tasks} (h : List.Forall₂ (fun P Q => ∃ g, KT P Q g) T T') :
    ∃ hlen : T.length = T'.length, ∃ G : Fin T.length → Key ≃ Key,
      ∀ i, KT (T.get i) (T'.get (finCongr hlen i)) (G i) := by
  rw [List.forall₂_iff_get] at h
  obtain ⟨hlen, h⟩ := h
  refine ⟨hlen, ?_⟩
  have : ∀ i : Fin T.length, ∃ g, KT (T.get i) (T'.get (finCongr hlen i)) g :=
    fun i => h i.1 i.2 (hlen ▸ i.2)
  choose G hG using this
  exact ⟨G, hG⟩

lemma forall₂_get {T T' : Tasks} {g : Key ≃ Key}
    (h : List.Forall₂ (fun P Q => KT P Q g) T T') (hlen : T.length = T'.length) :
    ∀ i, KT (T.get i) (T'.get (finCongr hlen i)) g := by
  have h' := List.forall₂_iff_get.1 h
  exact fun i => h'.2 i.1 i.2 (hlen ▸ i.2)

theorem part9 : ∀ (mode : Mode) (T S T' S' : Tasks), HasPacking mode T S →
    TasksIsomorphic T T' → TasksIsomorphic S S' →
    HasPacking mode T' S' ∧ T'.length = T.length ∧ S'.length = S.length := by
  intro mode T S T' S' h hT hS
  have hT' : List.Forall₂ (fun P Q => ∃ g, KT P Q g) T T' :=
    List.Forall₂.imp (fun P Q hPQ => by
      obtain ⟨he, π, hl, hr, ho⟩ := hPQ
      exact ⟨_, iso_KT' P Q he π hl hr ho⟩) hT
  have hS' : List.Forall₂ (fun P Q => ∃ g, KT P Q g) S S' :=
    List.Forall₂.imp (fun P Q hPQ => by
      obtain ⟨he, π, hl, hr, ho⟩ := hPQ
      exact ⟨_, iso_KT' P Q he π hl hr ho⟩) hS
  obtain ⟨hlT, GT, hGT⟩ := forall₂_choose hT'
  obtain ⟨hlS, GS, hGS⟩ := forall₂_choose hS'
  exact ⟨packing_transport mode _ _ _ _ _ _ (tc_idx hlT GT hGT) (tc_idx hlS GS hGS) h,
    hlT.symm, hlS.symm⟩

theorem part10 : ∀ (mode : Mode) (T S T' S' : Tasks), HasSLPacking mode T S →
    CommonRenaming T S T' S' →
    HasSLPacking mode T' S' ∧ T'.length = T.length ∧ S'.length = S.length := by
  intro mode T S T' S' h hc
  obtain ⟨m, π, hT, hS⟩ := hc
  have hT' : List.Forall₂ (fun P Q => KT P Q (keyEquiv π)) T T' := by
    refine hT.imp ?_
    rintro ⟨Ps, e⟩ ⟨Qs, e'⟩ ⟨he, hm, hQ⟩
    dsimp only at he hm hQ
    subst hm
    subst hQ
    exact iso_KT' ⟨Ps, e⟩ ⟨Ps.rename π, e'⟩ he π rfl rfl rfl
  have hS' : List.Forall₂ (fun P Q => KT P Q (keyEquiv π)) S S' := by
    refine hS.imp ?_
    rintro ⟨Ps, e⟩ ⟨Qs, e'⟩ ⟨he, hm, hQ⟩
    dsimp only at he hm hQ
    subst hm
    subst hQ
    exact iso_KT' ⟨Ps, e⟩ ⟨Ps.rename π, e'⟩ he π rfl rfl rfl
  have hlT := hT'.length_eq
  have hlS := hS'.length_eq
  have hGT := forall₂_get hT' hlT
  have hGS := forall₂_get hS' hlS
  exact ⟨sl_transport mode (keyEquiv π) _ _ _ _ _ _
    (tc_idx hlT (fun _ => keyEquiv π) hGT) (tc_idx hlS (fun _ => keyEquiv π) hGS)
    (fun x => rfl) (fun x => rfl) (same_transport (keyEquiv π) hT' hS') h, hlT.symm, hlS.symm⟩

end P2M_866a3514

theorem solution :
  (∀ P : Shape, P.Isomorphic P) ∧
  (∀ P Q : Shape, P.Isomorphic Q → Q.Isomorphic P) ∧
  (∀ P Q R : Shape, P.Isomorphic Q → Q.Isomorphic R → P.Isomorphic R) ∧
  (∀ P Q R : Shape, ((P.tensor Q).tensor R).Isomorphic (P.tensor (Q.tensor R))) ∧
  (∀ P Q : Shape, (P.tensor Q).Isomorphic (Q.tensor P)) ∧
  (∀ (P Q : Shape) (σ : Equiv.Perm (Fin 3)),
    ((P.tensor Q).exchange σ).Isomorphic ((P.exchange σ).tensor (Q.exchange σ))) ∧
  (∀ (P Q : Shape) (σ : Equiv.Perm (Fin 3)), P.Isomorphic Q →
    (P.exchange σ).Isomorphic (Q.exchange σ)) ∧
  (∀ P Q P' Q' : Shape, P.Isomorphic Q → P'.Isomorphic Q' →
    (P.tensor P').Isomorphic (Q.tensor Q')) ∧
  (∀ (mode : Mode) (T S T' S' : Tasks), HasPacking mode T S →
    TasksIsomorphic T T' → TasksIsomorphic S S' →
    HasPacking mode T' S' ∧ T'.length = T.length ∧ S'.length = S.length) ∧
  (∀ (mode : Mode) (T S T' S' : Tasks), HasSLPacking mode T S →
    CommonRenaming T S T' S' →
    HasSLPacking mode T' S' ∧ T'.length = T.length ∧ S'.length = S.length) :=
  ⟨P2M_866a3514.part1, P2M_866a3514.part2, P2M_866a3514.part3, P2M_866a3514.part4,
    P2M_866a3514.part5, P2M_866a3514.part6, P2M_866a3514.part7, P2M_866a3514.part8,
    P2M_866a3514.part9, P2M_866a3514.part10⟩
