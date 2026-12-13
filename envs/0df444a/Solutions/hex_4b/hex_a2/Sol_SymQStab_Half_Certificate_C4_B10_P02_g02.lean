-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:22:03.097063+00:00
-- url     : https://prove2.me/submissions/d041a21d-e219-4136-925c-c9f34232d0af

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_9e.hex_51.Def_YuHalf_Cert_Data_C4_B10_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B10_sub_65_p0 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 94244898 144058230) (.lf 110672907 169132560)) (.spT (.lf 94336934 142952953) (.lf 110780986 168051770))) (.spC (.spT (.lf 94429150 142062941) (.lf 110889277 167186293)) (.spT (.lf 94521366 141117939) (.lf 110997567 166265825)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_65_p1 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 94704085 140313026) (.lf 111212137 165509526)) (.spT (.lf 94889054 139938846) (.lf 111429348 164749287))) (.spC (.spT (.lf 95075111 139290099) (.lf 111647837 164149188)) (.spT (.lf 94916792 138561660) (.lf 111975571 163493721)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_65_p2 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 95362253 138225097) (.lf 112242468 162997361)) (.spT (.lf 95469021 137865734) (.lf 112627048 162502900))) (.spC (.spT (.lf 95748693 137353502) (.lf 112956984 162062843)) (.spT (.lf 96076439 136937509) (.lf 113343634 161731429)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_65_p3 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 96406659 136850484) (.lf 113733201 161285351)) (.spT (.lf 96783615 136532590) (.lf 114177905 161062999))) (.spC (.spT (.lf 97162235 136102335) (.lf 114624572 160728708)) (.spT (.lf 97542518 135781635) (.lf 115073200 160504393)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_65 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 94244898 144058230) (.lf 110672907 169132560)) (.spT (.lf 94336934 142952953) (.lf 110780986 168051770))) (.spC (.spT (.lf 94429150 142062941) (.lf 110889277 167186293)) (.spT (.lf 94521366 141117939) (.lf 110997567 166265825)))) (.spC (.spC (.spT (.lf 94704085 140313026) (.lf 111212137 165509526)) (.spT (.lf 94889054 139938846) (.lf 111429348 164749287))) (.spC (.spT (.lf 95075111 139290099) (.lf 111647837 164149188)) (.spT (.lf 94916792 138561660) (.lf 111975571 163493721))))) (.spC (.spC (.spC (.spT (.lf 95362253 138225097) (.lf 112242468 162997361)) (.spT (.lf 95469021 137865734) (.lf 112627048 162502900))) (.spC (.spT (.lf 95748693 137353502) (.lf 112956984 162062843)) (.spT (.lf 96076439 136937509) (.lf 113343634 161731429)))) (.spC (.spC (.spT (.lf 96406659 136850484) (.lf 113733201 161285351)) (.spT (.lf 96783615 136532590) (.lf 114177905 161062999))) (.spC (.spT (.lf 97162235 136102335) (.lf 114624572 160728708)) (.spT (.lf 97542518 135781635) (.lf 115073200 160504393)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B10_sub_65_p0 c4_B10_sub_65_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B10_sub_65_p2 c4_B10_sub_65_p3))

private theorem c4_B10_sub_66_p0 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 175949889 269581179) (.lf 208533201 320085314)) (.spT (.lf 176637865 267041879) (.lf 209348581 316925720))) (.spC (.spT (.lf 177588901 264307939) (.lf 210475734 314460360)) (.spT (.lf 178546019 262801767) (.lf 211610096 312397883)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_66_p1 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 179933609 261789552) (.lf 213254648 310938084)) (.spT (.lf 181344853 260149634) (.lf 214927233 309683645))) (.spC (.spT (.lf 182762348 259554150) (.lf 216607227 308629225)) (.spT (.lf 184557656 259288179) (.lf 218734999 307990893)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_66 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 175949889 269581179) (.lf 208533201 320085314)) (.spT (.lf 176637865 267041879) (.lf 209348581 316925720))) (.spC (.spT (.lf 177588901 264307939) (.lf 210475734 314460360)) (.spT (.lf 178546019 262801767) (.lf 211610096 312397883)))) (.spC (.spC (.spT (.lf 179933609 261789552) (.lf 213254648 310938084)) (.spT (.lf 181344853 260149634) (.lf 214927233 309683645))) (.spC (.spT (.lf 182762348 259554150) (.lf 216607227 308629225)) (.spT (.lf 184557656 259288179) (.lf 218734999 307990893))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B10_sub_66_p0 c4_B10_sub_66_p1)

theorem c4_B10_sub_67 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 337534476 519713191) (.lf 400040861 619723407)) (.spT (.lf 342185542 512049084) (.lf 405553235 611061105))) (.spC (.spT (.lf 346275310 507200259) (.lf 412309207 605445812)) (.spT (.lf 352757311 503752183) (.lf 420027310 602196084)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_68 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 650785662 1011907393) (.lf 650785662 1011907393)) (.lf 771301525 1207745671)) (.spT (.lf 672736766 991689900) (.lf 797317648 1184790268))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_69 :
    evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1235624844 1943894760) (.lf 1235624844 1943894760)) (.lf 1655057131 2652395244)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B10_sub_71_p0 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 14529148 20080271) (.lf 16754333 23156262)) (.spT (.lf 14507927 20052136) (.lf 16729862 23123634))) (.lf 21171189 29276059)) (.spT (.spT (.lf 14505169 20025928) (.lf 16689093 23089941)) (.lf 21150534 29203767))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_71_p1 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14472559 19947095) (.lf 16689078 23011106)) (.spT (.lf 14451380 19886451) (.lf 16664655 22945978))) (.lf 21129880 29110820)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_71_p2 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14430228 19828062) (.lf 16640263 22883110)) (.spT (.lf 14416136 19774169) (.lf 16624013 22826234))) (.lf 21088650 28987173)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_71_p3 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14388007 19709247) (.lf 16591576 22755356)) (.spT (.lf 14309195 19606930) (.lf 16575357 22714810))) (.lf 21047502 28863728)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_71_p4 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14281329 19538854) (.lf 16543078 22640681)) (.spT (.lf 14267341 19477081) (.lf 16526875 22575870))) (.lf 21027088 28751229)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_71_p5 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14250533 19457246) (.lf 16507405 22520144)) (.spT (.lf 14236711 19379974) (.lf 16491394 22472111))) (.lf 25412758 34704562)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_71_p6 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14222835 19330014) (.lf 16475320 22419137)) (.spT (.lf 14188314 19265533) (.lf 16435332 22347157))) (.lf 25551782 34739477)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_71_p7 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14142376 19205004) (.lf 16419266 22283616)) (.spT (.lf 14128618 19160082) (.lf 16403294 22235700))) (.lf 25514389 34617871)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_71_p8 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14108072 19104161) (.lf 16379440 22175306)) (.spT (.lf 14094335 19059305) (.lf 16363491 22127459))) (.lf 25477286 34507573)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_71_p9 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14048643 18987855) (.lf 16347511 22084942)) (.spT (.lf 14028104 18928650) (.lf 16323612 22021209))) (.lf 25452406 34389233)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_71_p10 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14007551 18877091) (.lf 16299696 21965119)) (.spT (.lf 13993872 18824395) (.lf 16283778 21909407))) (.lf 25427526 34281259)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_71_p11 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13980233 18779455) (.lf 16267907 21861461)) (.spT (.lf 13934825 18734761) (.lf 16252005 21813754))) (.lf 25402743 34173547)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_71_p12 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13914452 18688526) (.lf 16228245 21763018)) (.spT (.lf 13932502 18612233) (.lf 16212366 21715381))) (.lf 25365604 34072983)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_71_p13 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13918903 18583078) (.lf 16196541 21651563)) (.spT (.lf 13842064 18514822) (.lf 16180678 21611905))) (.lf 25340845 33965377)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_71_p14 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13835302 18461947) (.lf 16172773 21557517)) (.spT (.lf 13808174 18420450) (.lf 16141062 21509950))) (.lf 25328466 33881170)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_71_p15 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13797583 18377857) (.lf 16128682 21464987)) (.spT (.lf 13784175 18333834) (.lf 16113008 21417965))) (.lf 25453524 33770764)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_71 :
    evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14529148 20080271) (.lf 16754333 23156262)) (.spT (.lf 14507927 20052136) (.lf 16729862 23123634))) (.lf 21171189 29276059)) (.spT (.spT (.lf 14505169 20025928) (.lf 16689093 23089941)) (.lf 21150534 29203767))) (.spT (.spC (.spT (.lf 14472559 19947095) (.lf 16689078 23011106)) (.spT (.lf 14451380 19886451) (.lf 16664655 22945978))) (.lf 21129880 29110820))) (.spC (.spT (.spC (.spT (.lf 14430228 19828062) (.lf 16640263 22883110)) (.spT (.lf 14416136 19774169) (.lf 16624013 22826234))) (.lf 21088650 28987173)) (.spT (.spC (.spT (.lf 14388007 19709247) (.lf 16591576 22755356)) (.spT (.lf 14309195 19606930) (.lf 16575357 22714810))) (.lf 21047502 28863728)))) (.spC (.spC (.spT (.spC (.spT (.lf 14281329 19538854) (.lf 16543078 22640681)) (.spT (.lf 14267341 19477081) (.lf 16526875 22575870))) (.lf 21027088 28751229)) (.spT (.spC (.spT (.lf 14250533 19457246) (.lf 16507405 22520144)) (.spT (.lf 14236711 19379974) (.lf 16491394 22472111))) (.lf 25412758 34704562))) (.spC (.spT (.spC (.spT (.lf 14222835 19330014) (.lf 16475320 22419137)) (.spT (.lf 14188314 19265533) (.lf 16435332 22347157))) (.lf 25551782 34739477)) (.spT (.spC (.spT (.lf 14142376 19205004) (.lf 16419266 22283616)) (.spT (.lf 14128618 19160082) (.lf 16403294 22235700))) (.lf 25514389 34617871))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14108072 19104161) (.lf 16379440 22175306)) (.spT (.lf 14094335 19059305) (.lf 16363491 22127459))) (.lf 25477286 34507573)) (.spT (.spC (.spT (.lf 14048643 18987855) (.lf 16347511 22084942)) (.spT (.lf 14028104 18928650) (.lf 16323612 22021209))) (.lf 25452406 34389233))) (.spC (.spT (.spC (.spT (.lf 14007551 18877091) (.lf 16299696 21965119)) (.spT (.lf 13993872 18824395) (.lf 16283778 21909407))) (.lf 25427526 34281259)) (.spT (.spC (.spT (.lf 13980233 18779455) (.lf 16267907 21861461)) (.spT (.lf 13934825 18734761) (.lf 16252005 21813754))) (.lf 25402743 34173547)))) (.spC (.spC (.spT (.spC (.spT (.lf 13914452 18688526) (.lf 16228245 21763018)) (.spT (.lf 13932502 18612233) (.lf 16212366 21715381))) (.lf 25365604 34072983)) (.spT (.spC (.spT (.lf 13918903 18583078) (.lf 16196541 21651563)) (.spT (.lf 13842064 18514822) (.lf 16180678 21611905))) (.lf 25340845 33965377))) (.spC (.spT (.spC (.spT (.lf 13835302 18461947) (.lf 16172773 21557517)) (.spT (.lf 13808174 18420450) (.lf 16141062 21509950))) (.lf 25328466 33881170)) (.spT (.spC (.spT (.lf 13797583 18377857) (.lf 16128682 21464987)) (.spT (.lf 13784175 18333834) (.lf 16113008 21417965))) (.lf 25453524 33770764)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) c4_B10_sub_71_p0 c4_B10_sub_71_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) c4_B10_sub_71_p2 c4_B10_sub_71_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) c4_B10_sub_71_p4 c4_B10_sub_71_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) c4_B10_sub_71_p6 c4_B10_sub_71_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) c4_B10_sub_71_p8 c4_B10_sub_71_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) c4_B10_sub_71_p10 c4_B10_sub_71_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) c4_B10_sub_71_p12 c4_B10_sub_71_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) c4_B10_sub_71_p14 c4_B10_sub_71_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 94244898 144058230) (.lf 110672907 169132560)) (.spT (.lf 94336934 142952953) (.lf 110780986 168051770))) (.spC (.spT (.lf 94429150 142062941) (.lf 110889277 167186293)) (.spT (.lf 94521366 141117939) (.lf 110997567 166265825)))) (.spC (.spC (.spT (.lf 94704085 140313026) (.lf 111212137 165509526)) (.spT (.lf 94889054 139938846) (.lf 111429348 164749287))) (.spC (.spT (.lf 95075111 139290099) (.lf 111647837 164149188)) (.spT (.lf 94916792 138561660) (.lf 111975571 163493721))))) (.spC (.spC (.spC (.spT (.lf 95362253 138225097) (.lf 112242468 162997361)) (.spT (.lf 95469021 137865734) (.lf 112627048 162502900))) (.spC (.spT (.lf 95748693 137353502) (.lf 112956984 162062843)) (.spT (.lf 96076439 136937509) (.lf 113343634 161731429)))) (.spC (.spC (.spT (.lf 96406659 136850484) (.lf 113733201 161285351)) (.spT (.lf 96783615 136532590) (.lf 114177905 161062999))) (.spC (.spT (.lf 97162235 136102335) (.lf 114624572 160728708)) (.spT (.lf 97542518 135781635) (.lf 115073200 160504393)))))) = true) ∧
    (evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 175949889 269581179) (.lf 208533201 320085314)) (.spT (.lf 176637865 267041879) (.lf 209348581 316925720))) (.spC (.spT (.lf 177588901 264307939) (.lf 210475734 314460360)) (.spT (.lf 178546019 262801767) (.lf 211610096 312397883)))) (.spC (.spC (.spT (.lf 179933609 261789552) (.lf 213254648 310938084)) (.spT (.lf 181344853 260149634) (.lf 214927233 309683645))) (.spC (.spT (.lf 182762348 259554150) (.lf 216607227 308629225)) (.spT (.lf 184557656 259288179) (.lf 218734999 307990893))))) = true) ∧
    (evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 337534476 519713191) (.lf 400040861 619723407)) (.spT (.lf 342185542 512049084) (.lf 405553235 611061105))) (.spC (.spT (.lf 346275310 507200259) (.lf 412309207 605445812)) (.spT (.lf 352757311 503752183) (.lf 420027310 602196084)))) = true) ∧
    (evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 650785662 1011907393) (.lf 650785662 1011907393)) (.lf 771301525 1207745671)) (.spT (.lf 672736766 991689900) (.lf 797317648 1184790268))) = true) ∧
    (evalC4Tree fn4_B10_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1235624844 1943894760) (.lf 1235624844 1943894760)) (.lf 1655057131 2652395244)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B10_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14529148 20080271) (.lf 16754333 23156262)) (.spT (.lf 14507927 20052136) (.lf 16729862 23123634))) (.lf 21171189 29276059)) (.spT (.spT (.lf 14505169 20025928) (.lf 16689093 23089941)) (.lf 21150534 29203767))) (.spT (.spC (.spT (.lf 14472559 19947095) (.lf 16689078 23011106)) (.spT (.lf 14451380 19886451) (.lf 16664655 22945978))) (.lf 21129880 29110820))) (.spC (.spT (.spC (.spT (.lf 14430228 19828062) (.lf 16640263 22883110)) (.spT (.lf 14416136 19774169) (.lf 16624013 22826234))) (.lf 21088650 28987173)) (.spT (.spC (.spT (.lf 14388007 19709247) (.lf 16591576 22755356)) (.spT (.lf 14309195 19606930) (.lf 16575357 22714810))) (.lf 21047502 28863728)))) (.spC (.spC (.spT (.spC (.spT (.lf 14281329 19538854) (.lf 16543078 22640681)) (.spT (.lf 14267341 19477081) (.lf 16526875 22575870))) (.lf 21027088 28751229)) (.spT (.spC (.spT (.lf 14250533 19457246) (.lf 16507405 22520144)) (.spT (.lf 14236711 19379974) (.lf 16491394 22472111))) (.lf 25412758 34704562))) (.spC (.spT (.spC (.spT (.lf 14222835 19330014) (.lf 16475320 22419137)) (.spT (.lf 14188314 19265533) (.lf 16435332 22347157))) (.lf 25551782 34739477)) (.spT (.spC (.spT (.lf 14142376 19205004) (.lf 16419266 22283616)) (.spT (.lf 14128618 19160082) (.lf 16403294 22235700))) (.lf 25514389 34617871))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14108072 19104161) (.lf 16379440 22175306)) (.spT (.lf 14094335 19059305) (.lf 16363491 22127459))) (.lf 25477286 34507573)) (.spT (.spC (.spT (.lf 14048643 18987855) (.lf 16347511 22084942)) (.spT (.lf 14028104 18928650) (.lf 16323612 22021209))) (.lf 25452406 34389233))) (.spC (.spT (.spC (.spT (.lf 14007551 18877091) (.lf 16299696 21965119)) (.spT (.lf 13993872 18824395) (.lf 16283778 21909407))) (.lf 25427526 34281259)) (.spT (.spC (.spT (.lf 13980233 18779455) (.lf 16267907 21861461)) (.spT (.lf 13934825 18734761) (.lf 16252005 21813754))) (.lf 25402743 34173547)))) (.spC (.spC (.spT (.spC (.spT (.lf 13914452 18688526) (.lf 16228245 21763018)) (.spT (.lf 13932502 18612233) (.lf 16212366 21715381))) (.lf 25365604 34072983)) (.spT (.spC (.spT (.lf 13918903 18583078) (.lf 16196541 21651563)) (.spT (.lf 13842064 18514822) (.lf 16180678 21611905))) (.lf 25340845 33965377))) (.spC (.spT (.spC (.spT (.lf 13835302 18461947) (.lf 16172773 21557517)) (.spT (.lf 13808174 18420450) (.lf 16141062 21509950))) (.lf 25328466 33881170)) (.spT (.spC (.spT (.lf 13797583 18377857) (.lf 16128682 21464987)) (.spT (.lf 13784175 18333834) (.lf 16113008 21417965))) (.lf 25453524 33770764)))))) = true) :=
  ⟨c4_B10_sub_65, c4_B10_sub_66, c4_B10_sub_67, c4_B10_sub_68, c4_B10_sub_69, c4_B10_bot_s1_2, c4_B10_sub_71⟩
