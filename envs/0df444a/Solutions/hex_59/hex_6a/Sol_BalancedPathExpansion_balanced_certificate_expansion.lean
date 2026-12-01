-- Prove2me | solution 1 for BalancedPathExpansion.balanced_certificate_expansion
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T21:38:12.275624+00:00
-- url     : https://prove2.me/submissions/17941b8e-9db5-4e90-8f24-294141690f9b

import Definitions.hex_ad.hex_96.Def_Def_BalancedPathExpansion


namespace BalancedPathExpansion

lemma positivePath_endpoints {n k : ℕ} (clauses : Fin k → Poly (n + 1))
    (t : PathTree (n + 1) k) (hvalid : t.valid clauses)
    (hpositive : ∀ e ∈ t.leaves, positiveEdge e) :
    ∃ a b : Fin (n + 1), t.first = .pos a ∧ t.last = .pos b ∧
      b.val = a.val + t.leafCount := by
  induction t with
  | leaf e =>
      obtain ⟨a, b, ha, hb, hab, _⟩ := hpositive e (by simp [PathTree.leaves])
      refine ⟨a, b, ?_, ?_, ?_⟩
      · exact ha
      · exact hb
      · simpa [PathTree.leafCount, PathTree.leaves] using hab
  | split l r ihl ihr =>
      have hv : l.valid clauses ∧ r.valid clauses ∧ l.last = r.first := hvalid
      have hpl : ∀ e ∈ l.leaves, positiveEdge e := by
        intro e he
        exact hpositive e (by simp [PathTree.leaves, he])
      have hpr : ∀ e ∈ r.leaves, positiveEdge e := by
        intro e he
        exact hpositive e (by simp [PathTree.leaves, he])
      obtain ⟨a, b, hla, hlb, hlcount⟩ := ihl hv.1 hpl
      obtain ⟨c, d, hrc, hrd, hrcount⟩ := ihr hv.2.1 hpr
      have hbc : b = c := by
        have h := hv.2.2
        rw [hlb, hrc] at h
        exact Lit.pos.inj h
      subst c
      refine ⟨a, d, hla, hrd, ?_⟩
      simp only [PathTree.leafCount, PathTree.leaves, List.length_append] at hlcount hrcount ⊢
      omega

theorem positiveChain_leafCount_eq {n k : ℕ} (clauses : Fin k → Poly (n + 1))
    (t : PathTree (n + 1) k) (hvalid : t.valid clauses)
    (hfirst : t.first = .pos (startVar n)) (hlast : t.last = .pos (endVar n))
    (hpositive : ∀ e ∈ t.leaves, positiveEdge e) : t.leafCount = n := by
  obtain ⟨a, b, ha, hb, hcount⟩ := positivePath_endpoints clauses t hvalid hpositive
  have ha' : a = startVar n := Lit.pos.inj (ha.symm.trans hfirst)
  have hb' : b = endVar n := Lit.pos.inj (hb.symm.trans hlast)
  subst a
  subst b
  simpa [startVar, endVar] using hcount.symm

end BalancedPathExpansion



namespace BalancedPathExpansion

theorem support_add_card_le {n : ℕ} (p q : Poly n) :
    (p + q).support.card ≤ p.support.card + q.support.card := by
  exact (Finset.card_le_card MvPolynomial.support_add).trans (Finset.card_union_le _ _)

theorem support_mul_card_le {n : ℕ} (p q : Poly n) :
    (p * q).support.card ≤ p.support.card * q.support.card := by
  exact (Finset.card_le_card (MvPolynomial.support_mul p q)).trans Finset.card_add_le

theorem Lit.poly_card_le_two {n : ℕ} (l : Lit n) : l.poly.support.card ≤ 2 := by
  cases l with
  | pos i => simp [Lit.poly, MvPolynomial.support_X]
  | neg i =>
      have h := support_add_card_le (1 : Poly n) (MvPolynomial.X i)
      simpa [Lit.poly, MvPolynomial.support_X, MvPolynomial.support_one] using h

theorem Lit.one_add_poly_card_le_two {n : ℕ} (l : Lit n) :
    (1 + l.poly).support.card ≤ 2 := by
  cases l with
  | pos i =>
      have h := support_add_card_le (1 : Poly n) (MvPolynomial.X i)
      simpa [Lit.poly, MvPolynomial.support_X, MvPolynomial.support_one] using h
  | neg i =>
      have hid : (1 : Poly n) + (1 + MvPolynomial.X i) = MvPolynomial.X i := by
        have htwo : (1 : Poly n) + 1 = 0 := by
          have h := congrArg (MvPolynomial.C : F2 →+* Poly n) (CharTwo.add_self_eq_zero (1 : F2))
          simpa only [map_add, map_one, map_zero] using h
        rw [← add_assoc, htwo, zero_add]
      simp [Lit.poly, hid, MvPolynomial.support_X]

theorem clause_card_of_valid_leaf {n k : ℕ} (clauses : Fin k → Poly n) (e : Edge n k)
    (hv : (PathTree.leaf e).valid clauses) : (clauses e.clause).support.card ≤ 4 := by
  cases hu : e.unit
  · have hcl : clauses e.clause = e.source.poly * (1 + e.target.poly) := by
      simpa [PathTree.valid, hu] using hv
    rw [hcl]
    have h := support_mul_card_le e.source.poly (1 + e.target.poly)
    have hl := e.source.poly_card_le_two
    have hr := e.target.one_add_poly_card_le_two
    exact h.trans (by simpa using Nat.mul_le_mul hl hr)
  · have hpair : e.target = e.source.flip ∧ clauses e.clause = e.source.poly := by
      simpa [PathTree.valid, hu] using hv
    rw [hpair.2]
    exact le_trans e.source.poly_card_le_two (by omega)

end BalancedPathExpansion



namespace BalancedPathExpansion

theorem PathTree.coefficientTerms_clause_projection {n k : ℕ} (t : PathTree n k) :
    t.coefficientTerms.map Prod.snd = t.leaves.map Edge.clause := by
  induction t with
  | leaf e => simp [PathTree.coefficientTerms, PathTree.leaves]
  | split l r ihl ihr =>
      simp [PathTree.coefficientTerms, PathTree.leaves, List.map_append, List.map_map,
        Function.comp_def, ihl, ihr]

theorem PathTree.valid_clause_card {n k : ℕ} (clauses : Fin k → Poly n)
    (t : PathTree n k) (hv : t.valid clauses) (e : Edge n k) (he : e ∈ t.leaves) :
    (clauses e.clause).support.card ≤ 4 := by
  induction t with
  | leaf a =>
      have : e = a := by simpa [PathTree.leaves] using he
      subst e
      exact clause_card_of_valid_leaf clauses a hv
  | split l r ihl ihr =>
      have hh : e ∈ l.leaves ∨ e ∈ r.leaves := by simpa [PathTree.leaves] using he
      rcases hh with hl | hr
      · exact ihl hv.1 hl
      · exact ihr hv.2.1 hr

theorem PathTree.productMass_le_of_clause_card {n k : ℕ} (clauses : Fin k → Poly n)
    (t : PathTree n k) (B : ℕ)
    (hB : ∀ e ∈ t.leaves, (clauses e.clause).support.card ≤ B) :
    t.productMass clauses ≤ B * t.coefficientMass := by
  unfold PathTree.productMass PathTree.coefficientMass
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro pair hp
  have hmem : pair.2 ∈ t.leaves.map Edge.clause := by
    rw [← t.coefficientTerms_clause_projection]
    exact List.mem_map.mpr ⟨pair, hp, rfl⟩
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
  have hc : (clauses pair.2).support.card ≤ B := by simpa [heq] using hB e he
  calc
    (pair.1 * clauses pair.2).support.card ≤ pair.1.support.card * (clauses pair.2).support.card :=
      support_mul_card_le pair.1 (clauses pair.2)
    _ ≤ pair.1.support.card * B := Nat.mul_le_mul_left _ hc
    _ = B * pair.1.support.card := Nat.mul_comm _ _

theorem PathTree.productMass_le_four_coeff {n k : ℕ} (clauses : Fin k → Poly n)
    (t : PathTree n k) (hv : t.valid clauses) :
    t.productMass clauses ≤ 4 * t.coefficientMass := by
  exact t.productMass_le_of_clause_card clauses 4 (fun e he => t.valid_clause_card clauses hv e he)

theorem PathTree.leaf_valid_of_mem {n k : ℕ} (clauses : Fin k → Poly n)
    (t : PathTree n k) (hv : t.valid clauses) (e : Edge n k) (he : e ∈ t.leaves) :
    (PathTree.leaf e).valid clauses := by
  induction t with
  | leaf a =>
      have : e = a := by simpa [PathTree.leaves] using he
      subst e
      exact hv
  | split l r ihl ihr =>
      have hh : e ∈ l.leaves ∨ e ∈ r.leaves := by simpa [PathTree.leaves] using he
      rcases hh with hl | hr
      · exact ihl hv.1 hl
      · exact ihr hv.2.1 hr

theorem PathTree.productMass_le_two_coeff_of_positive {n k : ℕ}
    (clauses : Fin k → Poly (n + 1)) (t : PathTree (n + 1) k)
    (hv : t.valid clauses) (hpos : ∀ e ∈ t.leaves, positiveEdge e) :
    t.productMass clauses ≤ 2 * t.coefficientMass := by
  apply t.productMass_le_of_clause_card clauses 2
  intro e he
  obtain ⟨a, b, ha, hb, _, hu⟩ := hpos e he
  have hvleaf := t.leaf_valid_of_mem clauses hv e he
  have hcl : clauses e.clause = MvPolynomial.X a * (1 + MvPolynomial.X b) := by
    simpa [PathTree.valid, hu, ha, hb, Lit.poly] using hvleaf
  rw [hcl]
  have hm := support_mul_card_le (MvPolynomial.X a : Poly (n + 1)) (1 + MvPolynomial.X b)
  have hr : (1 + MvPolynomial.X b : Poly (n + 1)).support.card ≤ 2 := by
    simpa [Lit.poly] using (Lit.one_add_poly_card_le_two (Lit.pos b))
  simpa [MvPolynomial.support_X] using hm.trans (by simpa [MvPolynomial.support_X] using hr)

end BalancedPathExpansion



namespace BalancedPathExpansion

theorem pow_two_ceilLog2_le_two_mul (n : ℕ) (hn : 0 < n) :
    2 ^ ceilLog2 n ≤ 2 * n := by
  unfold ceilLog2
  split
  · simp
    omega
  · rename_i h
    have hnonzero : n - 1 ≠ 0 := by omega
    have hpow : 2 ^ Nat.log2 (n - 1) ≤ n - 1 := by
      by_contra hbad
      have hlt : n - 1 < 2 ^ Nat.log2 (n - 1) := by omega
      have hcontra := (Nat.log2_lt hnonzero).2 hlt
      omega
    rw [pow_succ]
    omega

end BalancedPathExpansion



namespace BalancedPathExpansion

theorem embed_zero {n k : ℕ} : embed (n := n) (k := k) 0 = 0 := by
  exact map_zero (MvPolynomial.rename Sum.inl)

theorem embed_one {n k : ℕ} : embed (n := n) (k := k) 1 = 1 := by
  exact map_one (MvPolynomial.rename Sum.inl)

theorem embed_add {n k : ℕ} (a b : Poly n) :
    embed (n := n) (k := k) (a + b) = embed a + embed b := by
  exact map_add (MvPolynomial.rename Sum.inl) a b

theorem embed_mul {n k : ℕ} (a b : Poly n) :
    embed (n := n) (k := k) (a * b) = embed a * embed b := by
  exact map_mul (MvPolynomial.rename Sum.inl) a b

theorem linear_placeholder {n k : ℕ} (j : Fin k) :
    linearInPlaceholders (placeholder (n := n) j) := by
  classical
  refine ⟨fun i => if i = j then 1 else 0, ?_⟩
  simp only [apply_ite, embed_one, embed_zero, one_mul, zero_mul]
  simp

theorem linear_add {n k : ℕ} {a b : Cert n k}
    (ha : linearInPlaceholders a) (hb : linearInPlaceholders b) :
    linearInPlaceholders (a + b) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨fun j => u j + v j, ?_⟩
  simp only [embed_add, add_mul, Finset.sum_add_distrib]
  rw [← hu, ← hv]

theorem linear_embed_mul {n k : ℕ} (p : Poly n) {a : Cert n k}
    (ha : linearInPlaceholders a) : linearInPlaceholders (embed p * a) := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨fun j => p * u j, ?_⟩
  simp only [embed_mul]
  rw [hu, Finset.mul_sum]
  simp only [mul_assoc]

theorem PathTree.certificate_linear {n k : ℕ} (t : PathTree n k) :
    linearInPlaceholders t.certificate := by
  induction t with
  | leaf e =>
      cases hu : e.unit
      · simpa [PathTree.certificate, hu] using (linear_placeholder (n := n) e.clause)
      · simpa [PathTree.certificate, hu] using
          (linear_embed_mul e.source.poly (linear_placeholder (n := n) e.clause))
  | split l r ihl ihr =>
      have h := linear_add (linear_embed_mul (1 + r.last.poly) ihl)
        (linear_embed_mul l.first.poly ihr)
      simpa [PathTree.certificate, embed_add, embed_one] using h

end BalancedPathExpansion



namespace BalancedPathExpansion

 theorem substitute_embed {n k : ℕ} (clauses : Fin k → Poly n) (p : Poly n) :
    substitute clauses (embed p) = p := by
  unfold substitute embed
  rw [MvPolynomial.eval₂_rename]
  change MvPolynomial.eval₂ MvPolynomial.C
    (fun i : Fin n => MvPolynomial.X i) p = p
  simp [MvPolynomial.eval₂_eta]

 theorem zeroPlaceholders_embed {n k : ℕ} (p : Poly n) :
    zeroPlaceholders (embed (n := n) (k := k) p) = p := by
  unfold zeroPlaceholders embed
  rw [MvPolynomial.eval₂_rename]
  change MvPolynomial.eval₂ MvPolynomial.C
    (fun i : Fin n => MvPolynomial.X i) p = p
  simp [MvPolynomial.eval₂_eta]

 theorem substitute_placeholder {n k : ℕ} (clauses : Fin k → Poly n) (j : Fin k) :
    substitute clauses (placeholder (n := n) j) = clauses j := by
  simp [substitute, placeholder]

 theorem zeroPlaceholders_placeholder {n k : ℕ} (j : Fin k) :
    zeroPlaceholders (placeholder (n := n) (k := k) j) = (0 : Poly n) := by
  simp [zeroPlaceholders, placeholder]


 theorem substitute_add {n k : ℕ} (clauses : Fin k → Poly n) (a b : Cert n k) :
    substitute clauses (a + b) = substitute clauses a + substitute clauses b := by
  simp [substitute, MvPolynomial.eval₂_add]

 theorem substitute_mul {n k : ℕ} (clauses : Fin k → Poly n) (a b : Cert n k) :
    substitute clauses (a * b) = substitute clauses a * substitute clauses b := by
  simp [substitute, MvPolynomial.eval₂_mul]

 theorem zeroPlaceholders_add {n k : ℕ} (a b : Cert n k) :
    zeroPlaceholders (a + b) = zeroPlaceholders a + zeroPlaceholders b := by
  simp [zeroPlaceholders, MvPolynomial.eval₂_add]

 theorem zeroPlaceholders_mul {n k : ℕ} (a b : Cert n k) :
    zeroPlaceholders (a * b) = zeroPlaceholders a * zeroPlaceholders b := by
  simp [zeroPlaceholders, MvPolynomial.eval₂_mul]
 theorem substitute_one {n k : ℕ} (clauses : Fin k → Poly n) :
    substitute clauses (1 : Cert n k) = 1 := by
  simp [substitute]

 theorem PathTree.zeroPlaceholders_certificate {n k : ℕ} (t : PathTree n k) :
    zeroPlaceholders t.certificate = 0 := by
  induction t with
  | leaf e =>
      cases h : e.unit
      · simp [PathTree.certificate, zeroPlaceholders_placeholder, h]
      · rw [PathTree.certificate, if_pos h, zeroPlaceholders_mul,
          zeroPlaceholders_embed, zeroPlaceholders_placeholder, mul_zero]
  | split l r ihl ihr =>
      simp only [PathTree.certificate, zeroPlaceholders_add, zeroPlaceholders_mul,
        zeroPlaceholders_embed, ihl, ihr]
      simp

 theorem Lit.flip_poly {n : ℕ} (l : Lit n) : l.flip.poly = 1 + l.poly := by
  cases l with
  | pos i => rfl
  | neg i =>
      have h : (1 : Poly n) + 1 = 0 := by
        have h0 := congrArg (MvPolynomial.C : F2 →+* Poly n)
          (CharTwo.add_self_eq_zero (1 : F2))
        simpa only [map_add, map_one, map_zero] using h0
      change MvPolynomial.X i = 1 + (1 + MvPolynomial.X i)
      rw [← add_assoc, h, zero_add]

 theorem PathTree.substitute_certificate_of_valid {n k : ℕ}
    (clauses : Fin k → Poly n) (t : PathTree n k) (hv : t.valid clauses) :
    substitute clauses t.certificate = t.first.poly * (1 + t.last.poly) := by
  induction t with
  | leaf e =>
      cases hu : e.unit
      · have hcl : clauses e.clause = e.source.poly * (1 + e.target.poly) := by
          simpa [PathTree.valid, hu] using hv
        simp [PathTree.certificate, hu, substitute_placeholder, hcl,
          PathTree.first, PathTree.last]
      · have hpair : e.target = e.source.flip ∧ clauses e.clause = e.source.poly := by
          simpa [PathTree.valid, hu] using hv
        rcases hpair with ⟨htgt, hcl⟩
        rw [PathTree.certificate, if_pos hu, substitute_mul, substitute_embed,
          substitute_placeholder, hcl]
        simp only [PathTree.first, PathTree.last, htgt]
        rw [Lit.flip_poly]
        have hp : e.source.poly + e.source.poly = 0 := ZModModule.add_self _
        simp only [mul_add, mul_one]
        rw [← add_assoc, hp, zero_add]
  | split l r ihl ihr =>
      rcases hv with ⟨hvl, hvr, hconn⟩
      simp only [PathTree.certificate]
      rw [substitute_add, substitute_mul, substitute_mul, substitute_add,
        substitute_one, substitute_embed, substitute_embed, ihl hvl, ihr hvr]
      simp only [PathTree.first, PathTree.last]
      rw [hconn]
      have hR : r.first.poly + r.first.poly = 0 := ZModModule.add_self _
      change (1 + r.last.poly) * (l.first.poly * (1 + r.first.poly)) +
        l.first.poly * (r.first.poly * (1 + r.last.poly)) =
        l.first.poly * (1 + r.last.poly)
      calc
        _ = l.first.poly * (1 + r.last.poly) *
            ((1 + r.first.poly) + r.first.poly) := by ring
        _ = l.first.poly * (1 + r.last.poly) := by
          rw [add_assoc, hR, add_zero, mul_one]
 theorem substitute_two_paths_eq_one {n k : ℕ} (clauses : Fin k → Poly n)
    (t u : PathTree n k) (hvt : t.valid clauses) (hvu : u.valid clauses)
    (hstart : t.last = t.first.flip) (hjoin : u.first = t.first.flip)
    (hend : u.last = t.first) :
    substitute clauses (t.certificate + u.certificate) = 1 := by
  rw [substitute_add, PathTree.substitute_certificate_of_valid clauses t hvt,
    PathTree.substitute_certificate_of_valid clauses u hvu, hjoin, hend, hstart]
  have hp : t.first.poly + t.first.poly = 0 := ZModModule.add_self _
  have hpq : t.first.poly * (t.first.flip.poly) +
      t.first.flip.poly * t.first.poly = 0 := by
    rw [mul_comm (t.first.flip.poly) t.first.poly]
    exact ZModModule.add_self _
  calc
    t.first.poly * (1 + t.first.flip.poly) +
        t.first.flip.poly * (1 + t.first.poly) =
        t.first.poly + t.first.flip.poly +
          (t.first.poly * t.first.flip.poly +
            t.first.flip.poly * t.first.poly) := by ring
    _ = t.first.poly + t.first.flip.poly := by rw [hpq, add_zero]
    _ = 1 := by
      rw [Lit.flip_poly]
      calc
        _ = t.first.poly + t.first.poly + 1 := by ac_rfl
        _ = 1 := by rw [hp, zero_add]

 theorem zeroPlaceholders_two_paths {n k : ℕ} (t u : PathTree n k) :
    zeroPlaceholders (t.certificate + u.certificate) = 0 := by
  rw [zeroPlaceholders_add, PathTree.zeroPlaceholders_certificate,
    PathTree.zeroPlaceholders_certificate, add_zero]

 theorem zeroPlaceholders_positive_chain {n k : ℕ}
    (t : PathTree (n + 1) k) (firstUnit lastUnit : Fin k) :
    zeroPlaceholders
      (t.certificate +
        embed (n := n + 1) (k := k) (1 + MvPolynomial.X (endVar n)) *
          placeholder (n := n + 1) firstUnit +
        placeholder (n := n + 1) lastUnit) = 0 := by
  rw [zeroPlaceholders_add, zeroPlaceholders_add,
    PathTree.zeroPlaceholders_certificate, zeroPlaceholders_mul,
    zeroPlaceholders_embed, zeroPlaceholders_placeholder,
    zeroPlaceholders_placeholder]
  simp

 theorem substitute_positive_chain_eq_one {n k : ℕ}
    (clauses : Fin k → Poly (n + 1)) (t : PathTree (n + 1) k)
    (firstUnit lastUnit : Fin k) (hvalid : t.valid clauses)
    (hfirst : t.first = .pos (startVar n))
    (hlast : t.last = .pos (endVar n))
    (hfirstClause : clauses firstUnit = 1 + MvPolynomial.X (startVar n))
    (hlastClause : clauses lastUnit = MvPolynomial.X (endVar n)) :
    substitute clauses
      (t.certificate +
        embed (n := n + 1) (k := k) (1 + MvPolynomial.X (endVar n)) *
          placeholder (n := n + 1) firstUnit +
        placeholder (n := n + 1) lastUnit) = 1 := by
  rw [substitute_add, substitute_add,
    PathTree.substitute_certificate_of_valid clauses t hvalid,
    substitute_mul, substitute_embed, substitute_placeholder, hfirstClause,
    substitute_placeholder, hlastClause, hfirst, hlast]
  let x : Poly (n + 1) := MvPolynomial.X (startVar n)
  let y : Poly (n + 1) := MvPolynomial.X (endVar n)
  change x * (1 + y) + (1 + y) * (1 + x) + y = 1
  have hx : x + x = 0 := ZModModule.add_self _
  have hy : y + y = 0 := ZModModule.add_self _
  have hxy : x * y + x * y = 0 := ZModModule.add_self _
  calc
    _ = 1 + (x + x) + (y + y) + (x * y + x * y) := by ring
    _ = 1 := by rw [hx, hy, hxy]; simp
 theorem general_identity_triple {n k : ℕ} (clauses : Fin k → Poly n)
    (t u : PathTree n k) (hvt : t.valid clauses) (hvu : u.valid clauses)
    (hstart : t.last = t.first.flip) (hjoin : u.first = t.first.flip)
    (hend : u.last = t.first) :
    zeroPlaceholders (t.certificate + u.certificate) = 0 ∧
      substitute clauses (t.certificate + u.certificate) = 1 ∧
      linearInPlaceholders (t.certificate + u.certificate) := by
  refine ⟨zeroPlaceholders_two_paths t u,
    substitute_two_paths_eq_one clauses t u hvt hvu hstart hjoin hend, ?_⟩
  exact linear_add (PathTree.certificate_linear t) (PathTree.certificate_linear u)

 theorem positive_chain_identity_triple {n k : ℕ}
    (clauses : Fin k → Poly (n + 1)) (t : PathTree (n + 1) k)
    (firstUnit lastUnit : Fin k) (hvalid : t.valid clauses)
    (hfirst : t.first = .pos (startVar n))
    (hlast : t.last = .pos (endVar n))
    (hfirstClause : clauses firstUnit = 1 + MvPolynomial.X (startVar n))
    (hlastClause : clauses lastUnit = MvPolynomial.X (endVar n)) :
    zeroPlaceholders
      (t.certificate +
        embed (n := n + 1) (k := k) (1 + MvPolynomial.X (endVar n)) *
          placeholder (n := n + 1) firstUnit +
        placeholder (n := n + 1) lastUnit) = 0 ∧
      substitute clauses
        (t.certificate +
          embed (n := n + 1) (k := k) (1 + MvPolynomial.X (endVar n)) *
            placeholder (n := n + 1) firstUnit +
          placeholder (n := n + 1) lastUnit) = 1 ∧
      linearInPlaceholders
        (t.certificate +
          embed (n := n + 1) (k := k) (1 + MvPolynomial.X (endVar n)) *
            placeholder (n := n + 1) firstUnit +
          placeholder (n := n + 1) lastUnit) := by
  refine ⟨zeroPlaceholders_positive_chain t firstUnit lastUnit,
    substitute_positive_chain_eq_one clauses t firstUnit lastUnit hvalid hfirst hlast
      hfirstClause hlastClause, ?_⟩
  exact linear_add
    (linear_add (PathTree.certificate_linear t)
      (linear_embed_mul (1 + MvPolynomial.X (endVar n))
        (linear_placeholder firstUnit)))
    (linear_placeholder lastUnit)


end BalancedPathExpansion



noncomputable section
namespace BalancedPathExpansion

 theorem embed_literal_totalDegree_le_one {n k : ℕ} (l : Lit n) :
    (embed l.poly : Cert n k).totalDegree ≤ 1 := by
  have h := MvPolynomial.totalDegree_rename_le
    (Sum.inl : Fin n → Fin n ⊕ Fin k) l.poly
  cases l with
  | pos i =>
      simpa [embed, Lit.poly, MvPolynomial.totalDegree_X] using h
  | neg i =>
      have hpoly : (1 + MvPolynomial.X i : Poly n).totalDegree ≤ 1 := by
        calc
          _ ≤ max (1 : Poly n).totalDegree (MvPolynomial.X i).totalDegree :=
            MvPolynomial.totalDegree_add _ _
          _ ≤ 1 := by simp
      exact h.trans hpoly

 theorem PathTree.certificate_degree_le_height_add_two {n k : ℕ}
    (t : PathTree n k) :
    t.certificate.totalDegree ≤ t.height + 2 := by
  induction t with
  | leaf e =>
      by_cases hu : e.unit
      · have hs : (embed e.source.poly : Cert n k).totalDegree ≤ 1 := by
          have h := MvPolynomial.totalDegree_rename_le
            (Sum.inl : Fin n → Fin n ⊕ Fin k) e.source.poly
          have hp : e.source.poly.totalDegree ≤ 1 := by
            cases e.source with
            | pos i => simp [Lit.poly]
            | neg i =>
                change (1 + MvPolynomial.X i).totalDegree ≤ 1
                calc
                  _ ≤ max (1 : Poly n).totalDegree (MvPolynomial.X i).totalDegree :=
                    MvPolynomial.totalDegree_add _ _
                  _ ≤ 1 := by simp
          exact h.trans hp
        simp only [PathTree.certificate, PathTree.height, hu, if_pos]
        change (embed e.source.poly * placeholder e.clause).totalDegree ≤ 2
        calc
          _ ≤ (embed e.source.poly).totalDegree +
              (placeholder e.clause).totalDegree := MvPolynomial.totalDegree_mul _ _
          _ ≤ 1 + 1 := Nat.add_le_add hs (by simp [placeholder])
          _ = 2 := by omega
      · simp [PathTree.certificate, PathTree.height, hu, placeholder]
  | split l r ihl ihr =>
      have hlast := embed_literal_totalDegree_le_one (n := n) (k := k) r.last
      have hfirst := embed_literal_totalDegree_le_one (n := n) (k := k) l.first
      have hfactor : (1 + embed r.last.poly : Cert n k).totalDegree ≤ 1 := by
        calc
          _ ≤ max (1 : Cert n k).totalDegree (embed r.last.poly).totalDegree :=
            MvPolynomial.totalDegree_add _ _
          _ ≤ 1 := by simp [hlast]
      change ((1 + embed r.last.poly) * l.certificate +
        embed l.first.poly * r.certificate).totalDegree ≤
          (1 + max l.height r.height) + 2
      calc
        _ ≤ max ((1 + embed r.last.poly) * l.certificate).totalDegree
              (embed l.first.poly * r.certificate).totalDegree :=
          MvPolynomial.totalDegree_add _ _
        _ ≤ max (1 + l.certificate.totalDegree) (1 + r.certificate.totalDegree) := by
          apply max_le_max
          · exact (MvPolynomial.totalDegree_mul _ _).trans
              (Nat.add_le_add_right hfactor _)
          · exact (MvPolynomial.totalDegree_mul _ _).trans
              (Nat.add_le_add_right hfirst _)
        _ ≤ (1 + max l.height r.height) + 2 := by omega

 theorem PathTree.certificate_degree_le_height_add_one_of_no_units
    {n k : ℕ} (t : PathTree n k)
    (hunit : ∀ e ∈ t.leaves, e.unit = false) :
    t.certificate.totalDegree ≤ t.height + 1 := by
  induction t with
  | leaf e =>
      have hu : e.unit = false := hunit e (by simp [PathTree.leaves])
      simp [PathTree.certificate, PathTree.height, hu, placeholder]
  | split l r ihl ihr =>
      have hl : ∀ e ∈ l.leaves, e.unit = false := by
        intro e he
        exact hunit e (by simp [PathTree.leaves, he])
      have hr : ∀ e ∈ r.leaves, e.unit = false := by
        intro e he
        exact hunit e (by simp [PathTree.leaves, he])
      have hld := ihl hl
      have hrd := ihr hr
      have hlast := embed_literal_totalDegree_le_one (n := n) (k := k) r.last
      have hfirst := embed_literal_totalDegree_le_one (n := n) (k := k) l.first
      have hfactor : (1 + embed r.last.poly : Cert n k).totalDegree ≤ 1 := by
        calc
          _ ≤ max (1 : Cert n k).totalDegree (embed r.last.poly).totalDegree :=
            MvPolynomial.totalDegree_add _ _
          _ ≤ 1 := by simp [hlast]
      change ((1 + embed r.last.poly) * l.certificate +
        embed l.first.poly * r.certificate).totalDegree ≤
          (1 + max l.height r.height) + 1
      calc
        _ ≤ max ((1 + embed r.last.poly) * l.certificate).totalDegree
              (embed l.first.poly * r.certificate).totalDegree :=
          MvPolynomial.totalDegree_add _ _
        _ ≤ max (1 + l.certificate.totalDegree) (1 + r.certificate.totalDegree) := by
          apply max_le_max
          · exact (MvPolynomial.totalDegree_mul _ _).trans
              (Nat.add_le_add_right hfactor _)
          · exact (MvPolynomial.totalDegree_mul _ _).trans
              (Nat.add_le_add_right hfirst _)
        _ ≤ (1 + max l.height r.height) + 1 := by omega
 theorem GeneralClaim_certificate_degree_bound {n k : ℕ}
    (clauses : Fin k → Poly n) (t u : PathTree n k)
    (hunit : ∀ e ∈ t.leaves ++ u.leaves, e.unit = false)
    (hts : t.shallow) (hus : u.shallow) :
    (t.certificate + u.certificate).totalDegree ≤
      1 + max (ceilLog2 t.leafCount) (ceilLog2 u.leafCount) := by
  have htdeg := PathTree.certificate_degree_le_height_add_one_of_no_units t
    (by intro e he; exact hunit e (by simp [he]))
  have hudeg := PathTree.certificate_degree_le_height_add_one_of_no_units u
    (by intro e he; exact hunit e (by simp [he]))
  have hadd := MvPolynomial.totalDegree_add t.certificate u.certificate
  change t.height ≤ ceilLog2 t.leafCount at hts
  change u.height ≤ ceilLog2 u.leafCount at hus
  have hbound : t.certificate.totalDegree ≤
      1 + max (ceilLog2 t.leafCount) (ceilLog2 u.leafCount) := by omega
  have hubound : u.certificate.totalDegree ≤
      1 + max (ceilLog2 t.leafCount) (ceilLog2 u.leafCount) := by omega
  have hmax : max t.certificate.totalDegree u.certificate.totalDegree ≤
      1 + max (ceilLog2 t.leafCount) (ceilLog2 u.leafCount) := by
    calc
      _ ≤ max (1 + max (ceilLog2 t.leafCount) (ceilLog2 u.leafCount))
          (1 + max (ceilLog2 t.leafCount) (ceilLog2 u.leafCount)) :=
        max_le_max hbound hubound
      _ = _ := max_self _
  exact hadd.trans hmax

 theorem GeneralClaim_certificate_degree_bound_two {n k : ℕ}
    (clauses : Fin k → Poly n) (t u : PathTree n k)
    (hts : t.shallow) (hus : u.shallow) :
    (t.certificate + u.certificate).totalDegree ≤
      2 + max (ceilLog2 t.leafCount) (ceilLog2 u.leafCount) := by
  have htdeg := PathTree.certificate_degree_le_height_add_two t
  have hudeg := PathTree.certificate_degree_le_height_add_two u
  have hadd := MvPolynomial.totalDegree_add t.certificate u.certificate
  change t.height ≤ ceilLog2 t.leafCount at hts
  change u.height ≤ ceilLog2 u.leafCount at hus
  have hbound : t.certificate.totalDegree ≤
      2 + max (ceilLog2 t.leafCount) (ceilLog2 u.leafCount) := by omega
  have hubound : u.certificate.totalDegree ≤
      2 + max (ceilLog2 t.leafCount) (ceilLog2 u.leafCount) := by omega
  have hmax : max t.certificate.totalDegree u.certificate.totalDegree ≤
      2 + max (ceilLog2 t.leafCount) (ceilLog2 u.leafCount) := by
    calc
      _ ≤ max (2 + max (ceilLog2 t.leafCount) (ceilLog2 u.leafCount))
          (2 + max (ceilLog2 t.leafCount) (ceilLog2 u.leafCount)) :=
        max_le_max hbound hubound
      _ = _ := max_self _
  exact hadd.trans hmax

 theorem PositiveChain_certificate_degree_bound {n k : ℕ}
    (clauses : Fin k → Poly (n + 1)) (t : PathTree (n + 1) k)
    (firstUnit lastUnit : Fin k)
    (hn : 0 < n) (hv : t.valid clauses) (hs : t.shallow)
    (hfirst : t.first = .pos (startVar n))
    (hlast : t.last = .pos (endVar n))
    (hpositive : ∀ e ∈ t.leaves, positiveEdge e) :
    let firstCoefficient : Poly (n + 1) := 1 + MvPolynomial.X (endVar n)
    let c := t.certificate + embed firstCoefficient * placeholder firstUnit +
      placeholder lastUnit
    c.totalDegree ≤ 2 + ceilLog2 n := by
  dsimp only
  have hcount := positiveChain_leafCount_eq clauses t hv hfirst hlast hpositive
  have hnonunit : ∀ e ∈ t.leaves, e.unit = false := by
    intro e he
    obtain ⟨a, b, _, _, _, hunit⟩ := hpositive e he
    exact hunit
  have htdeg := PathTree.certificate_degree_le_height_add_one_of_no_units t hnonunit
  have hheight : t.height ≤ ceilLog2 n := by
    simpa [PathTree.shallow, hcount] using hs
  have hcoeff : (embed (1 + MvPolynomial.X (endVar n)) : Cert (n + 1) k).totalDegree ≤ 1 := by
    have hpoly : (1 + MvPolynomial.X (endVar n) : Poly (n + 1)).totalDegree ≤ 1 := by
      calc
        _ ≤ max (1 : Poly (n + 1)).totalDegree
            (MvPolynomial.X (endVar n)).totalDegree :=
          MvPolynomial.totalDegree_add _ _
        _ ≤ 1 := by simp
    exact (MvPolynomial.totalDegree_rename_le
      (Sum.inl : Fin (n + 1) → Fin (n + 1) ⊕ Fin k) _).trans hpoly
  have hterm : ((embed (1 + MvPolynomial.X (endVar n)) *
      placeholder firstUnit : Cert (n + 1) k)).totalDegree ≤ 2 := by
    calc
      _ ≤ (embed (1 + MvPolynomial.X (endVar n))).totalDegree +
          (placeholder firstUnit).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + 1 := Nat.add_le_add hcoeff (by simp [placeholder])
      _ = 2 := by omega
  have hlastdeg : (placeholder lastUnit : Cert (n + 1) k).totalDegree = 1 := by
    simp [placeholder]
  have hdeg1 := MvPolynomial.totalDegree_add
    (t.certificate : Cert (n + 1) k)
    (embed (1 + MvPolynomial.X (endVar n)) * placeholder firstUnit)
  have hdeg2 := MvPolynomial.totalDegree_add
    (t.certificate + embed (1 + MvPolynomial.X (endVar n)) * placeholder firstUnit)
    (placeholder lastUnit)
  omega
end BalancedPathExpansion


namespace BalancedPathExpansion

theorem sum_support_mul_le {n k : ℕ} (xs : List (Poly n × Fin k))
    (p : Poly n) :
    (xs.map fun z => (p * z.1).support.card).sum ≤
      p.support.card * (xs.map fun z => z.1.support.card).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      calc
        (p * x.1).support.card +
            (xs.map fun z => (p * z.1).support.card).sum
            ≤ p.support.card * x.1.support.card +
                p.support.card * (xs.map fun z => z.1.support.card).sum :=
              Nat.add_le_add (support_mul_card_le p x.1) ih
        _ = p.support.card *
              (x.1.support.card + (xs.map fun z => z.1.support.card).sum) := by
              rw [Nat.mul_add]

theorem PathTree.coefficientMass_split_le {n k : ℕ} (l r : PathTree n k) :
    (PathTree.split l r).coefficientMass ≤
      2 * (l.coefficientMass + r.coefficientMass) := by
  have hl := sum_support_mul_le l.coefficientTerms (1 + r.last.poly)
  have hr := sum_support_mul_le r.coefficientTerms l.first.poly
  have hc₁ := Lit.one_add_poly_card_le_two r.last
  have hc₂ := Lit.poly_card_le_two l.first
  have hla :
      (l.coefficientTerms.map fun z => ((1 + r.last.poly) * z.1).support.card).sum ≤
        2 * l.coefficientMass := by
    calc
      _ ≤ (1 + r.last.poly).support.card * l.coefficientMass := by
        simpa [PathTree.coefficientMass] using hl
      _ ≤ 2 * l.coefficientMass :=
        Nat.mul_le_mul_right _ hc₁
  have hra :
      (r.coefficientTerms.map fun z => (l.first.poly * z.1).support.card).sum ≤
        2 * r.coefficientMass := by
    calc
      _ ≤ l.first.poly.support.card * r.coefficientMass := by
        simpa [PathTree.coefficientMass] using hr
      _ ≤ 2 * r.coefficientMass :=
        Nat.mul_le_mul_right _ hc₂
  simp only [PathTree.coefficientMass, PathTree.coefficientTerms,
    List.map_append, List.sum_append, List.map_map, Function.comp_def]
  calc
    _ ≤ 2 * l.coefficientMass + 2 * r.coefficientMass :=
      Nat.add_le_add hla hra
    _ = 2 * (l.coefficientMass + r.coefficientMass) := by rw [Nat.mul_add]
/-- Every tree has at least one leaf. -/
theorem PathTree.one_le_leafCount {n k : ℕ} (t : PathTree n k) :
    1 ≤ t.leafCount := by
  induction t with
  | leaf e => simp [PathTree.leafCount, PathTree.leaves]
  | split l r ihl ihr =>
      simp only [PathTree.leafCount, PathTree.leaves, List.length_append] at *
      omega

/-- The gate estimate retains ten units of slack per leaf. -/
theorem PathTree.gateCost_add_ten_le_thirteen_leafCount
    {n k : ℕ} (t : PathTree n k) :
    t.gateCost + 10 ≤ 13 * t.leafCount := by
  induction t with
  | leaf e =>
      have he : e.source.extraCost ≤ 2 := by
        cases e.source <;> simp [Lit.extraCost]
      simp only [PathTree.gateCost, PathTree.leafCount, PathTree.leaves,
        List.length_cons, List.length_nil]
      split <;> omega
  | split l r ihl ihr =>
      have hfirst : l.first.extraCost ≤ 2 := by
        cases l.first <;> simp [Lit.extraCost]
      have hlast : r.last.extraCost ≤ 2 := by
        cases r.last <;> simp [Lit.extraCost]
      simp only [PathTree.gateCost, PathTree.leafCount, PathTree.leaves,
        List.length_append] at *
      omega

/-- Gate accounting is bounded directly by the number of leaves. -/
theorem PathTree.gateCost_le_sixteen_leafCount {n k : ℕ} (t : PathTree n k) :
    t.gateCost ≤ 16 * t.leafCount := by
  have h := PathTree.gateCost_add_ten_le_thirteen_leafCount t
  have hp := PathTree.one_le_leafCount t
  omega
theorem PathTree.first_pos_of_positive {n k : ℕ} (t : PathTree (n + 1) k)
    (hpositive : ∀ e ∈ t.leaves, positiveEdge e) :
    ∃ i, t.first = Lit.pos i := by
  induction t with
  | leaf e =>
      obtain ⟨a, _, ha, _, _, _⟩ := hpositive e (by simp [PathTree.leaves])
      exact ⟨a, ha⟩
  | split l r ihl ihr =>
      have hleft : ∀ e ∈ l.leaves, positiveEdge e := by
        intro e he
        exact hpositive e (by simp [PathTree.leaves, he])
      obtain ⟨i, hi⟩ := ihl hleft
      exact ⟨i, hi⟩

lemma pow_three_mono {a b : ℕ} (h : a ≤ b) : 3 ^ a ≤ 3 ^ b := by
  induction b with
  | zero =>
      have : a = 0 := by omega
      simp [this]
  | succ b ih =>
      by_cases hab : a ≤ b
      · have hpow := ih hab
        have hmul : 3 ^ b * 1 ≤ 3 ^ b * 3 :=
          Nat.mul_le_mul_left _ (by decide : 1 ≤ 3)
        rw [Nat.pow_succ]
        exact le_trans hpow (by simpa using hmul)
      · have : a = b + 1 := by omega
        subst a
        exact le_rfl

theorem PathTree.coefficientMass_le_three_pow_height
    {n k : ℕ} (t : PathTree (n + 1) k)
    (hpositive : ∀ e ∈ t.leaves, positiveEdge e) :
    t.coefficientMass ≤ 3 ^ t.height := by
  induction t with
  | leaf e =>
      have he := hpositive e (by simp [PathTree.leaves])
      obtain ⟨a, b, _, _, _, hunit⟩ := he
      have hu : e.unit = false := hunit
      simp [PathTree.coefficientMass, PathTree.coefficientTerms, PathTree.height, hu]
  | split l r ihl ihr =>
      have hleft : ∀ e ∈ l.leaves, positiveEdge e := by
        intro e he
        exact hpositive e (by simp [PathTree.leaves, he])
      have hright : ∀ e ∈ r.leaves, positiveEdge e := by
        intro e he
        exact hpositive e (by simp [PathTree.leaves, he])
      have hfirst := PathTree.first_pos_of_positive l hleft
      obtain ⟨i, hi⟩ := hfirst
      have hrightMul := sum_support_mul_le r.coefficientTerms l.first.poly
      have hleftMul := sum_support_mul_le l.coefficientTerms (1 + r.last.poly)
      have hleftCard := Lit.one_add_poly_card_le_two r.last
      have hrightCard : l.first.poly.support.card = 1 := by
        rw [hi]
        simp [Lit.poly, MvPolynomial.support_X]
      have hla :
          (l.coefficientTerms.map fun z => ((1 + r.last.poly) * z.1).support.card).sum ≤
            2 * l.coefficientMass := by
        calc
          _ ≤ (1 + r.last.poly).support.card * l.coefficientMass := by
            simpa [PathTree.coefficientMass] using hleftMul
          _ ≤ 2 * l.coefficientMass := Nat.mul_le_mul_right _ hleftCard
      have hra :
          (r.coefficientTerms.map fun z => (l.first.poly * z.1).support.card).sum ≤
            r.coefficientMass := by
        calc
          _ ≤ l.first.poly.support.card * r.coefficientMass := by
            simpa [PathTree.coefficientMass] using hrightMul
          _ = r.coefficientMass := by rw [hrightCard]; simp
      simp only [PathTree.coefficientMass, PathTree.coefficientTerms,
        List.map_append, List.sum_append, List.map_map, Function.comp_def]
      have hrec :
          (l.coefficientTerms.map fun z => ((1 + r.last.poly) * z.1).support.card).sum +
            (r.coefficientTerms.map fun z => (l.first.poly * z.1).support.card).sum ≤
              2 * l.coefficientMass + r.coefficientMass :=
        Nat.add_le_add hla hra
      have hlm := ihl hleft
      have hrm := ihr hright
      have hlpow := pow_three_mono (Nat.le_max_left l.height r.height)
      have hrpow := pow_three_mono (Nat.le_max_right l.height r.height)
      have hstep :
          2 * l.coefficientMass + r.coefficientMass ≤
            2 * 3 ^ max l.height r.height + 3 ^ max l.height r.height := by
        exact Nat.add_le_add
          ((Nat.mul_le_mul_left 2 hlm).trans (Nat.mul_le_mul_left 2 hlpow))
          (hrm.trans hrpow)
      change
        (l.coefficientTerms.map fun z => ((1 + r.last.poly) * z.1).support.card).sum +
          (r.coefficientTerms.map fun z => (l.first.poly * z.1).support.card).sum ≤
            3 ^ (1 + max l.height r.height)
      rw [show 1 + max l.height r.height = max l.height r.height + 1 by omega,
        Nat.pow_succ]
      omega
theorem positiveChain_mass_bounds
    (n k : ℕ) (clauses : Fin k → Poly (n + 1)) (t : PathTree (n + 1) k)
    (firstUnit lastUnit : Fin k)
    (hn : 0 < n) (hv : t.valid clauses) (hshallow : t.shallow)
    (hfirst : t.first = .pos (startVar n))
    (hlast : t.last = .pos (endVar n))
    (hpositive : ∀ e ∈ t.leaves, positiveEdge e)
    (hfirstClause : clauses firstUnit = 1 + MvPolynomial.X (startVar n))
    (hlastClause : clauses lastUnit = MvPolynomial.X (endVar n)) :
    t.gateCost + 5 ≤ 16 * n + 5 ∧
    t.coefficientMass + ((1 : Poly (n + 1)) + MvPolynomial.X (endVar n)).support.card + 1 ≤
      3 ^ (ceilLog2 n) + 3 ∧
    t.productMass clauses +
      ((1 + MvPolynomial.X (endVar n)) * clauses firstUnit).support.card +
      (clauses lastUnit).support.card ≤ 2 * 3 ^ (ceilLog2 n) + 5 := by
  have hcount := positiveChain_leafCount_eq clauses t hv hfirst hlast hpositive
  have hcoeff := PathTree.coefficientMass_le_three_pow_height t hpositive
  change t.height ≤ ceilLog2 t.leafCount at hshallow
  have hheight : t.height ≤ ceilLog2 n := by
    simpa [hcount] using hshallow
  have hpow : 3 ^ t.height ≤ 3 ^ ceilLog2 n := pow_three_mono hheight
  have hgate := PathTree.gateCost_le_sixteen_leafCount t
  have hprod := PathTree.productMass_le_two_coeff_of_positive clauses t hv hpositive
  have hfirstSupport :
      (1 + MvPolynomial.X (endVar n) : Poly (n + 1)).support.card ≤ 2 := by
    simpa [Lit.poly] using
      (Lit.one_add_poly_card_le_two (Lit.pos (endVar n)))
  have hstartSupport :
      (1 + MvPolynomial.X (startVar n) : Poly (n + 1)).support.card ≤ 2 := by
    simpa [Lit.poly] using
      (Lit.one_add_poly_card_le_two (Lit.pos (startVar n)))
  have hmulSupport :
      ((1 + MvPolynomial.X (endVar n)) * clauses firstUnit).support.card ≤ 4 := by
    calc
      _ ≤ (1 + MvPolynomial.X (endVar n)).support.card *
          (clauses firstUnit).support.card := support_mul_card_le _ _
      _ ≤ 2 * 2 := Nat.mul_le_mul hfirstSupport
        (by rw [hfirstClause]; exact hstartSupport)
      _ = 4 := by omega
  have hlastSupport : (clauses lastUnit).support.card ≤ 1 := by
    rw [hlastClause]
    simp [MvPolynomial.support_X]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcount] at hgate
    omega
  · omega
  · omega

end BalancedPathExpansion



namespace BalancedPathExpansion

private theorem pow_two_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b with
  | zero =>
      have : a = 0 := by omega
      simp [this]
  | succ b ih =>
      by_cases hab : a ≤ b
      · have hpow := ih hab
        have hmul : 2 ^ b * 1 ≤ 2 ^ b * 2 := Nat.mul_le_mul_left _ (by decide)
        rw [Nat.pow_succ]
        exact le_trans hpow (by simpa using hmul)
      · have : a = b + 1 := by omega
        subst a
        exact le_rfl

theorem PathTree.coefficientMass_le_pow_height_succ_mul_leafCount
    {n k : ℕ} (t : PathTree n k) :
    t.coefficientMass ≤ 2 ^ (t.height + 1) * t.leafCount := by
  induction t with
  | leaf e =>
      have hc : (if e.unit then e.source.poly else 1).support.card ≤ 2 := by
        split
        · exact Lit.poly_card_le_two e.source
        · simp
      simpa [PathTree.coefficientMass, PathTree.coefficientTerms, PathTree.height,
        PathTree.leafCount, PathTree.leaves] using hc
  | split l r ihl ihr =>
      have hmass := PathTree.coefficientMass_split_le l r
      have hlpow := pow_two_mono
        (Nat.add_le_add_right (Nat.le_max_left l.height r.height) 1)
      have hrpow := pow_two_mono
        (Nat.add_le_add_right (Nat.le_max_right l.height r.height) 1)
      have hsum : l.coefficientMass + r.coefficientMass ≤
          2 ^ (max l.height r.height + 1) *
            (l.leafCount + r.leafCount) := by
        calc
          _ ≤ 2 ^ (max l.height r.height + 1) * l.leafCount +
              2 ^ (max l.height r.height + 1) * r.leafCount :=
            Nat.add_le_add
              (le_trans ihl (Nat.mul_le_mul_right _ hlpow))
              (le_trans ihr (Nat.mul_le_mul_right _ hrpow))
          _ = 2 ^ (max l.height r.height + 1) *
              (l.leafCount + r.leafCount) := by rw [← Nat.mul_add]
      simp only [PathTree.height, PathTree.leafCount, PathTree.leaves,
        List.length_append]
      calc
        _ ≤ 2 * (l.coefficientMass + r.coefficientMass) := hmass
        _ ≤ 2 * (2 ^ (max l.height r.height + 1) *
              (l.leafCount + r.leafCount)) := Nat.mul_le_mul_left _ hsum
        _ = 2 ^ ((1 + max l.height r.height) + 1) *
              (l.leafCount + r.leafCount) := by
            rw [show (1 + max l.height r.height) + 1 =
              (max l.height r.height + 1) + 1 by omega, Nat.pow_succ]
            ring

theorem PathTree.coefficientMass_le_four_leafCount_sq
    {n k : ℕ} (t : PathTree n k) (hshallow : t.shallow) :
    t.coefficientMass ≤ 4 * t.leafCount * t.leafCount := by
  have hleaf := PathTree.one_le_leafCount t
  have hlog := pow_two_ceilLog2_le_two_mul t.leafCount hleaf
  have hpow : 2 ^ (t.height + 1) ≤ 2 ^ (ceilLog2 t.leafCount + 1) :=
    pow_two_mono (Nat.add_le_add_right hshallow 1)
  calc
    t.coefficientMass ≤ 2 ^ (t.height + 1) * t.leafCount :=
      PathTree.coefficientMass_le_pow_height_succ_mul_leafCount t
    _ ≤ 2 ^ (ceilLog2 t.leafCount + 1) * t.leafCount :=
      Nat.mul_le_mul_right _ hpow
    _ = 2 * (2 ^ ceilLog2 t.leafCount) * t.leafCount := by
      rw [Nat.pow_succ]
      ring
    _ ≤ 2 * (2 * t.leafCount) * t.leafCount := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog)
    _ = 4 * t.leafCount * t.leafCount := by ring

theorem general_coefficientMass_bound {n k : ℕ} (clauses : Fin k → Poly n)
    (t u : PathTree n k) (hvt : t.valid clauses) (hvu : u.valid clauses)
    (hst : t.shallow) (hsu : u.shallow) :
    t.coefficientMass + u.coefficientMass ≤
      4 * (t.leafCount + u.leafCount) * (t.leafCount + u.leafCount) := by
  have ht := PathTree.coefficientMass_le_four_leafCount_sq t hst
  have hu := PathTree.coefficientMass_le_four_leafCount_sq u hsu
  have hab := Nat.add_le_add ht hu
  have hta : t.leafCount ≤ t.leafCount + u.leafCount := by omega
  have hub : u.leafCount ≤ t.leafCount + u.leafCount := by omega
  calc
    _ ≤ 4 * t.leafCount * t.leafCount +
        4 * u.leafCount * u.leafCount := hab
    _ ≤ 4 * t.leafCount * (t.leafCount + u.leafCount) +
        4 * u.leafCount * (t.leafCount + u.leafCount) :=
      Nat.add_le_add
        (Nat.mul_le_mul_left (4 * t.leafCount) hta)
        (Nat.mul_le_mul_left (4 * u.leafCount) hub)
    _ = 4 * (t.leafCount + u.leafCount) *
        (t.leafCount + u.leafCount) := by ring

theorem general_productMass_bound {n k : ℕ} (clauses : Fin k → Poly n)
    (t u : PathTree n k) (hvt : t.valid clauses) (hvu : u.valid clauses)
    (hst : t.shallow) (hsu : u.shallow) :
    t.productMass clauses + u.productMass clauses ≤
      16 * (t.leafCount + u.leafCount) * (t.leafCount + u.leafCount) := by
  have hc := general_coefficientMass_bound clauses t u hvt hvu hst hsu
  have ht := PathTree.productMass_le_four_coeff clauses t hvt
  have hu := PathTree.productMass_le_four_coeff clauses u hvu
  have hprod := Nat.add_le_add ht hu
  have hprod' : t.productMass clauses + u.productMass clauses ≤
      4 * (t.coefficientMass + u.coefficientMass) := by
    rw [Nat.mul_add]
    exact hprod
  calc
    _ ≤ 4 * (t.coefficientMass + u.coefficientMass) := hprod'
    _ ≤ 4 * (4 * (t.leafCount + u.leafCount) *
        (t.leafCount + u.leafCount)) := Nat.mul_le_mul_left _ hc
    _ = 16 * (t.leafCount + u.leafCount) *
        (t.leafCount + u.leafCount) := by ring

end BalancedPathExpansion



namespace BalancedPathExpansion

theorem positive_chain_complete : PositiveChainClaim := by
  intro n k clauses t firstUnit lastUnit hn hv hs hfirst hlast hpos hfirstClause hlastClause
  dsimp only
  obtain ⟨hz, hi, hlin⟩ := positive_chain_identity_triple clauses t firstUnit lastUnit hv
    hfirst hlast hfirstClause hlastClause
  obtain ⟨hgate, hcoeff, hprod⟩ := positiveChain_mass_bounds n k clauses t firstUnit lastUnit
    hn hv hs hfirst hlast hpos hfirstClause hlastClause
  refine ⟨hz, hi, hlin, ?_, hgate, hcoeff, hprod⟩
  exact PositiveChain_certificate_degree_bound clauses t firstUnit lastUnit hn hv hs hfirst hlast hpos

end BalancedPathExpansion



namespace BalancedPathExpansion

theorem general_complete : GeneralClaim := by
  intro n k clauses t u hvt hvu hst hsu hstart hjoin hend
  dsimp only
  obtain ⟨hz, hi, hlin⟩ := general_identity_triple clauses t u hvt hvu hstart hjoin hend
  have hgate : t.gateCost + u.gateCost + 1 ≤
      16 * (t.leafCount + u.leafCount) + 1 := by
    have ht := t.gateCost_le_sixteen_leafCount
    have hu := u.gateCost_le_sixteen_leafCount
    omega
  refine ⟨hz, hi, hlin, ?_, ?_, hgate, ?_, ?_⟩
  · exact GeneralClaim_certificate_degree_bound_two clauses t u hst hsu
  · intro hunit
    exact GeneralClaim_certificate_degree_bound clauses t u hunit hst hsu
  · exact general_coefficientMass_bound clauses t u hvt hvu hst hsu
  · exact general_productMass_bound clauses t u hvt hvu hst hsu

end BalancedPathExpansion


theorem solution : BalancedPathExpansion.FullStatement :=
  ⟨BalancedPathExpansion.general_complete, BalancedPathExpansion.positive_chain_complete⟩

#print axioms solution
